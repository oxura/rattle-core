// SPDX-License-Identifier: Apache-2.0
// One running request and one replaceable pending request per active lane.
// Database operations and their acknowledgements form a separate FIFO.
#include "activity.h"
#include "jobs.h"
#include "http.h"
#ifdef RATTLE_DEVICE
#include "device.h"
#endif
#ifdef RATTLE_SQLITE
#include "database.h"
#endif
#ifdef RATTLE_HOT
#include "reload.h"
#endif
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <sys/eventfd.h>
#include <unistd.h>

enum { WORK = 17, ATTACH = 1 << 8, DB_BACKLOG = 8 };
#define CANCEL_JOB (UINT32_C(1) << 28)
#define CANCEL_GROUP (CANCEL_JOB | (6u << 24))

struct task {
    _Alignas(16) uint8_t scratch[2 * JOB_CAP];
    _Atomic uint32_t cancelled;
};
_Static_assert(offsetof(struct task, cancelled) == 2 * JOB_CAP, "WORK attachment offset");

struct waiting {
    struct waiting *next;
    uint32_t id, size;
    uint8_t bytes[];
};

struct jobs {
    pthread_mutex_t lock;
    pthread_cond_t work;
    pthread_t thread;
    int ready;
    struct host *host; // only dereferenced by the looper
#ifdef RATTLE_SQLITE
    JavaVM *vm;
    jobject database;
#endif
    bool stop;
#ifdef RATTLE_HTTP
    struct http_job http;
#endif
#ifdef RATTLE_HOT
    const struct generation *model;
#endif
    uint64_t generation;
    uint32_t running, pending, size, completed, length;
    uint8_t *queued;
    uint32_t group; // only the looper changes membership, on submission
    struct waiting *first, *last;
    unsigned backlog;
    struct task task;
};

static void dispose(struct jobs *q) {
    pthread_cond_destroy(&q->work);
    pthread_mutex_destroy(&q->lock);
    close(q->ready);
#ifdef RATTLE_HTTP
    free(q->http.files);
#endif
    free(q->queued);
    free(q);
}

static void complete(struct jobs *q, uint32_t n) {
    q->completed = q->running & JOB_TOKEN;
    q->length = n;
    if (TEMP_FAILURE_RETRY(eventfd_write(q->ready, 1)) < 0 && errno != EAGAIN)
        ERROR("Cannot notify Android about a completed task");
}

#ifdef RATTLE_HTTP
// Called under the queue lock. Do not wait for DNS or a blocked Java call
// before delivering a timeout. The worker still owns the rest of scratch.
void jobs_timeout(struct jobs *q) {
    q->http.cancelled = true;
    ++q->generation;
    q->task.scratch[JOB_CAP] = HTTP_TIMEOUT;
    complete(q, 1);
}
#endif

static void *worker(void *arg) {
    struct jobs *q = arg;
    pthread_mutex_lock(&q->lock);
    uint8_t *scratch = q->task.scratch;
    while (!q->stop || (q->pending & DB_JOB) || q->first) {
        // A DB response owns the output half until the looper takes it.
        // On shutdown there are no more callbacks; drain accepted writes.
        if (q->first && !q->pending && (!q->completed || q->stop)) {
            struct waiting *next = q->first;
            q->first = next->next;
            if (!q->first) q->last = NULL;
            --q->backlog;
            q->pending = next->id;
            q->size = next->size;
            memcpy(scratch, next->bytes, next->size);
            free(next);
        }
        if (!q->pending) { pthread_cond_wait(&q->work, &q->lock); continue; }
        uint64_t current = q->generation;
        uint32_t id = q->pending, n = q->size;
        q->pending = 0;
        if (q->queued) {
            memcpy(scratch, q->queued, n);
            free(q->queued);
            q->queued = NULL;
        }
        q->running = id;
        // Only the worker resets this flag, after the previous invocation
        // has returned. Even a replacement with the same id is distinct.
        if (!(id & (DB_JOB | DEVICE_JOB | HTTP_JOB)))
            atomic_store_explicit(&q->task.cancelled, 0, memory_order_relaxed);
#ifdef RATTLE_HTTP
        if (id & HTTP_JOB) q->http.cancelled = false;
#endif
#ifdef RATTLE_HOT
        const struct generation *model = q->model;
#endif
        pthread_mutex_unlock(&q->lock);
        uint32_t length;
        if (id & DB_JOB) {
#ifdef RATTLE_SQLITE
            length = database_run(q->vm, q->database, scratch, n);
#else
            scratch[JOB_CAP] = 2;
            length = 1;
#endif
        } else if (id & DEVICE_JOB) {
            scratch[JOB_CAP] = 7; // device::Error::Disabled
            length = 1;
        } else if (id & HTTP_JOB) {
#ifdef RATTLE_HTTP
            length = http_run(&q->http, scratch, n);
#else
            scratch[JOB_CAP] = HTTP_DISABLED;
            length = 1;
#endif
        } else {
#ifdef RATTLE_HOT
            uint64_t result = reload_call(model, (uint8_t *)&q->task, WORK | ATTACH, id, n);
#else
            uint64_t result = rattle_entry((uint8_t *)&q->task, WORK | ATTACH, id, n);
#endif
            length = result && result <= JOB_CAP + 1 ? (uint32_t)result - 1 : UINT32_MAX;
        }
        pthread_mutex_lock(&q->lock);
#ifdef RATTLE_HTTP
        if (q->stop && (id & HTTP_JOB)) {
            pthread_mutex_unlock(&q->lock);
            dispose(q);
            return NULL;
        }
#endif
        if (current == q->generation && !q->stop) complete(q, length);
        q->running = 0;
    }
    pthread_mutex_unlock(&q->lock);
    return NULL;
}

static int deliver(int fd, int events, void *opaque) {
    (void)events;
    struct jobs *q = opaque;
    struct host *h = q->host;
    eventfd_t count;
    if (TEMP_FAILURE_RETRY(eventfd_read(fd, &count)) < 0) return 1;
    pthread_mutex_lock(&q->lock);
    uint32_t id = q->completed, n = q->length;
    q->completed = 0;
    if (id && n <= JOB_CAP) memcpy(h->model, q->task.scratch + JOB_CAP, n);
    if (q->first) pthread_cond_signal(&q->work);
    pthread_mutex_unlock(&q->lock);
    if (id) job_result(h, id, n);
    return 1;
}

static struct jobs *open_jobs(struct host *h) {
    struct jobs *q = calloc(1, sizeof *q);
    if (!q) return NULL;
    q->ready = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
    if (q->ready < 0) goto failed;
    if (pthread_mutex_init(&q->lock, NULL)) goto close_fd;
#ifdef RATTLE_HTTP
    pthread_condattr_t attr;
    if (pthread_condattr_init(&attr)) goto mutex;
    int error = pthread_condattr_setclock(&attr, CLOCK_MONOTONIC) || pthread_cond_init(&q->work, &attr);
    pthread_condattr_destroy(&attr);
    if (error) goto mutex;
    q->http.queue = q;
    q->http.lock = &q->lock;
    q->http.wake = &q->work;
#else
    if (pthread_cond_init(&q->work, NULL)) goto mutex;
#endif
    q->host = h;
#ifndef RATTLE_MANUAL_POLL
    ALooper *looper = ALooper_forThread();
    if (ALooper_addFd(looper, q->ready, ALOOPER_POLL_CALLBACK, ALOOPER_EVENT_INPUT, deliver, q) != 1) goto cond;
#endif
    if (!pthread_create(&q->thread, NULL, worker, q)) return q;
#ifndef RATTLE_MANUAL_POLL
    ALooper_removeFd(looper, q->ready);
cond:
#endif
    pthread_cond_destroy(&q->work);
mutex:
    pthread_mutex_destroy(&q->lock);
close_fd:
    close(q->ready);
failed:
    free(q);
    return NULL;
}

static void cancel_running(struct jobs *q) {
#ifdef RATTLE_HTTP
    if (q->running & HTTP_JOB) q->http.cancelled = true;
#endif
    if (q->running && !(q->running & (DB_JOB | DEVICE_JOB | HTTP_JOB)))
        atomic_store_explicit(&q->task.cancelled, 1, memory_order_release);
}

// Zero invalidates pending work when the owning page is replaced. A stale
// eventfd wakeup is harmless: it cannot claim an old result after this lock.
static uint32_t schedule(struct host *h, unsigned lane, uint32_t id, uint32_t n, uint32_t group) {
    if (!h->jobs[lane] && !id) return 1;
    if (!h->jobs[lane]) h->jobs[lane] = open_jobs(h);
    struct jobs *q = h->jobs[lane];
    if (!q) return 0;
    pthread_mutex_lock(&q->lock);
    if ((id & DB_JOB) && (q->pending || q->running || q->completed || q->first)) {
        // Never apply latest-wins to a transaction or its acknowledgement.
        struct waiting *next = q->backlog < DB_BACKLOG ? malloc(sizeof *next + n) : NULL;
        if (!next) {
            pthread_mutex_unlock(&q->lock);
            ERROR("Database queue full; wait for completed before submitting another transaction");
            return 0;
        }
        next->next = NULL;
        next->id = id;
        next->size = n;
        memcpy(next->bytes, h->model, n);
        if (q->last) q->last->next = next;
        else q->first = next;
        q->last = next;
        ++q->backlog;
        pthread_mutex_unlock(&q->lock);
        return 1;
    }
#ifdef RATTLE_SQLITE
    if ((id & DB_JOB) && !q->database && !q->running && database_open(h)) {
        q->vm = h->app->activity->vm;
        q->database = h->database;
    }
#endif
    // WORK owns scratch only while the lock is released. The common idle
    // case needs a single copy and no 32 KiB permanent pending buffer.
    if (id && n && q->running && !q->queued) {
        q->queued = malloc(JOB_CAP);
        if (!q->queued) { pthread_mutex_unlock(&q->lock); return 0; }
    }
    if (!id || !q->running) {
        free(q->queued);
        q->queued = NULL;
    }
    cancel_running(q);
#ifdef RATTLE_HTTP
    // Publish these once, before the first HTTP request. Even a failed
    // path allocation must not race the worker with a later assignment.
    if ((id & HTTP_JOB) && !q->http.vm) {
        q->http.vm = h->app->activity->vm;
        q->http.files = strdup(h->app->activity->internalDataPath);
    }
#endif
    ++q->generation;
    q->completed = 0;
    q->group = group;
    q->pending = id;
    q->size = n;
    if (id) {
#ifdef RATTLE_HOT
        q->model = (id & (HTTP_JOB | DB_JOB | DEVICE_JOB)) ? NULL : (struct generation *)h->model;
#endif
        if (n) memcpy(q->running ? q->queued : q->task.scratch, h->model, n);
    }
    if (id || (q->running & HTTP_JOB)) pthread_cond_signal(&q->work);
    pthread_mutex_unlock(&q->lock);
    return 1;
}

uint32_t rattle_schedule(struct host *h, uint64_t command, uint32_t n) {
    uint32_t group = command >> 32, op = command;
    if (n > JOB_CAP) return 0;
    if (!command || (op == CANCEL_GROUP && group)) {
        // Membership follows the newest submission, not a retiring worker.
        // Cancelling its old group must not remove an unrelated replacement.
        for (unsigned i = 0; i < 4; ++i)
            if (h->jobs[i] && (!group || h->jobs[i]->group == group)) schedule(h, i, 0, 0, 0);
        if (group) return 1;
#ifdef RATTLE_DEVICE
        return device_request(h, 0, 0);
#else
        return schedule(h, 5, 0, 0, 0);
#endif
    }
    unsigned lane = (op >> 24) & 7;
    uint32_t kind = op & (HTTP_JOB | DEVICE_JOB | DB_JOB);
    uint32_t id = op & JOB_TOKEN;
    if (!id) return !group && lane < 4 && (op & CANCEL_JOB) && schedule(h, lane, 0, 0, 0);
    if (op & CANCEL_JOB) return 0;
    if (kind == DEVICE_JOB && !group) {
#ifdef RATTLE_DEVICE
        return device_request(h, id, n);
#else
        return schedule(h, 5, kind | id, n, 0);
#endif
    }
    if (kind == DB_JOB && !group) return schedule(h, 4, kind | id, n, 0);
    return lane < 4 && (kind == 0 || kind == HTTP_JOB) && schedule(h, lane, kind | id, n, group);
}

#ifdef RATTLE_HOT
bool jobs_busy(struct host *h) {
#ifdef RATTLE_DEVICE
    if (device_busy(h)) return true;
#endif
    for (unsigned i = 0; i < 6; ++i) {
        struct jobs *q = h->jobs[i];
        if (!q) continue;
        pthread_mutex_lock(&q->lock);
        bool busy = q->pending || q->running || q->completed || q->first;
        if (!busy) q->model = NULL;
        pthread_mutex_unlock(&q->lock);
        if (busy) return true;
    }
    return false;
}
#endif

static bool stop_lane(struct jobs *q) {
#ifndef RATTLE_MANUAL_POLL
    ALooper_removeFd(ALooper_forThread(), q->ready);
#endif
    pthread_mutex_lock(&q->lock);
    q->stop = true;
    cancel_running(q);
    pthread_cond_signal(&q->work);
#ifdef RATTLE_HTTP
    // Android waits for this looper on destruction. A resolver or Java I/O
    // call may outlive cancellation. Only the HTTP path is self-contained:
    // it owns a copy of the files path and never executes a hot module.
    if (q->running & HTTP_JOB) {
        pthread_detach(q->thread);
        pthread_mutex_unlock(&q->lock);
        return false;
    }
#endif
    pthread_mutex_unlock(&q->lock);
    return true;
}

void jobs_close(struct host *h) {
    // Signal every child before waiting for any of them. Compute workers
    // must be joined before their model code can be unloaded.
    for (unsigned i = 0; i < 6; ++i)
        if (h->jobs[i] && !stop_lane(h->jobs[i])) h->jobs[i] = NULL;
    for (unsigned i = 0; i < 6; ++i) {
        struct jobs *q = h->jobs[i];
        if (!q) continue;
        pthread_join(q->thread, NULL);
        dispose(q);
        h->jobs[i] = NULL;
    }
}
