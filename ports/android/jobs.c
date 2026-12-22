// SPDX-License-Identifier: Apache-2.0
// One running request and one replaceable pending request per active lane.
// Database operations are serialized independently of page-scoped work.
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
#include <stdlib.h>
#include <string.h>
#include <sys/eventfd.h>
#include <unistd.h>

enum { WORK = 17 };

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
    model_fn entry;
#endif
    uint64_t generation;
    uint32_t running, pending, size, completed, length;
    uint8_t *queued;
    _Alignas(16) uint8_t scratch[2 * JOB_CAP];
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
    q->scratch[JOB_CAP] = HTTP_TIMEOUT;
    complete(q, 1);
}
#endif

static void *worker(void *arg) {
    struct jobs *q = arg;
    pthread_mutex_lock(&q->lock);
    while (!q->stop || (q->pending & DB_JOB)) {
        if (!q->pending) { pthread_cond_wait(&q->work, &q->lock); continue; }
        uint64_t current = q->generation;
        uint32_t id = q->pending, n = q->size;
        q->pending = 0;
        if (q->queued) {
            memcpy(q->scratch, q->queued, n);
            free(q->queued);
            q->queued = NULL;
        }
        q->running = id;
#ifdef RATTLE_HTTP
        if (id & HTTP_JOB) q->http.cancelled = false;
#endif
#ifdef RATTLE_HOT
        model_fn entry = q->entry;
#else
        uint64_t (*entry)(uint8_t *, uint64_t, uint32_t, uint32_t) = rattle_entry;
#endif
        pthread_mutex_unlock(&q->lock);
        uint32_t length;
        if (id & DB_JOB) {
#ifdef RATTLE_SQLITE
            length = database_run(q->vm, q->database, q->scratch, n);
#else
            q->scratch[JOB_CAP] = 2;
            length = 1;
#endif
        } else if (id & DEVICE_JOB) {
            q->scratch[JOB_CAP] = 7; // device::Error::Disabled
            length = 1;
        } else if (id & HTTP_JOB) {
#ifdef RATTLE_HTTP
            length = http_run(&q->http, q->scratch, n);
#else
            q->scratch[JOB_CAP] = HTTP_DISABLED;
            length = 1;
#endif
        } else {
            uint64_t result = entry(q->scratch, WORK, id, n);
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
    if (id && n <= JOB_CAP) memcpy(h->model, q->scratch + JOB_CAP, n);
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
    ALooper *looper = ALooper_forThread();
    q->host = h;
    if (ALooper_addFd(looper, q->ready, ALOOPER_POLL_CALLBACK, ALOOPER_EVENT_INPUT, deliver, q) != 1) goto cond;
    if (!pthread_create(&q->thread, NULL, worker, q)) return q;
    ALooper_removeFd(looper, q->ready);
cond:
    pthread_cond_destroy(&q->work);
mutex:
    pthread_mutex_destroy(&q->lock);
close_fd:
    close(q->ready);
failed:
    free(q);
    return NULL;
}

// Zero invalidates pending work when the owning page is replaced. A stale
// eventfd wakeup is harmless: it cannot claim an old result after this lock.
static uint32_t schedule(struct host *h, unsigned lane, uint32_t id, uint32_t n) {
    if (!h->jobs[lane] && !id) return 1;
    if (!h->jobs[lane]) h->jobs[lane] = open_jobs(h);
    struct jobs *q = h->jobs[lane];
    if (!q) return 0;
    pthread_mutex_lock(&q->lock);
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
#ifdef RATTLE_HTTP
    if (q->running & HTTP_JOB) q->http.cancelled = true;
    // Publish these once, before the first HTTP request. Even a failed
    // path allocation must not race the worker with a later assignment.
    if ((id & HTTP_JOB) && !q->http.vm) {
        q->http.vm = h->app->activity->vm;
        q->http.files = strdup(h->app->activity->internalDataPath);
    }
#endif
    ++q->generation;
    q->completed = 0;
    q->pending = id;
    q->size = n;
    if (id) {
#ifdef RATTLE_HOT
        q->entry = (id & (HTTP_JOB | DB_JOB | DEVICE_JOB)) ? NULL : reload_entry(h);
#endif
        if (n) memcpy(q->running ? q->queued : q->scratch, h->model, n);
    }
    if (id || (q->running & HTTP_JOB)) pthread_cond_signal(&q->work);
    pthread_mutex_unlock(&q->lock);
    return 1;
}

uint32_t rattle_schedule(struct host *h, uint32_t command, uint32_t n) {
    if (n > JOB_CAP) return 0;
    if (!command) {
        for (unsigned i = 0; i < 4; ++i) schedule(h, i, 0, 0);
#ifdef RATTLE_DEVICE
        return device_request(h, 0, 0);
#else
        return schedule(h, 5, 0, 0);
#endif
    }
    unsigned lane = (command >> 24) & 7;
    uint32_t kind = command & (HTTP_JOB | DEVICE_JOB | DB_JOB);
    uint32_t id = command & JOB_TOKEN;
    if (!id) return lane < 4 && schedule(h, lane, 0, 0);
    if (kind == DEVICE_JOB) {
#ifdef RATTLE_DEVICE
        return device_request(h, id, n);
#else
        return schedule(h, 5, kind | id, n);
#endif
    }
    if (kind == DB_JOB) return schedule(h, 4, kind | id, n);
    return lane < 4 && (kind == 0 || kind == HTTP_JOB) && schedule(h, lane, kind | id, n);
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
        bool busy = q->pending || q->running || q->completed;
        if (!busy) q->entry = NULL;
        pthread_mutex_unlock(&q->lock);
        if (busy) return true;
    }
    return false;
}
#endif

static void close_lane(struct jobs *q) {
    ALooper_removeFd(ALooper_forThread(), q->ready);
    pthread_mutex_lock(&q->lock);
    q->stop = true;
    pthread_cond_signal(&q->work);
#ifdef RATTLE_HTTP
    // Android waits for this looper on destruction. A resolver or Java I/O
    // call may outlive cancellation. Only the HTTP path is self-contained:
    // it owns a copy of the files path and never executes a hot module.
    if (q->running & HTTP_JOB) {
        q->http.cancelled = true;
        pthread_detach(q->thread);
        pthread_mutex_unlock(&q->lock);
        return;
    }
#endif
    pthread_mutex_unlock(&q->lock);
    pthread_join(q->thread, NULL);
    dispose(q);
}

void jobs_close(struct host *h) {
    for (unsigned i = 0; i < 6; ++i) {
        if (h->jobs[i]) close_lane(h->jobs[i]);
        h->jobs[i] = NULL;
    }
}
