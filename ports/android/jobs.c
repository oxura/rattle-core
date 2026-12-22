// SPDX-License-Identifier: Apache-2.0
// One running request and one replaceable pending request per Activity.
// No session, JNI reference or window is passed to the worker.
#include "activity.h"
#include "jobs.h"
#ifdef RATTLE_HOT
#include "reload.h"
#endif
#include <errno.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <sys/eventfd.h>
#include <unistd.h>

enum { CAP = 32768, WORK = 17 };

struct jobs {
    pthread_mutex_t lock;
    pthread_cond_t work;
    pthread_t thread;
    int ready;
    bool stop, running;
#ifdef RATTLE_HOT
    model_fn entry;
#endif
    uint64_t generation;
    uint32_t pending, size, completed, length;
    uint8_t *queued;
    _Alignas(16) uint8_t scratch[2 * CAP];
};

static void *worker(void *arg) {
    struct jobs *q = arg;
    pthread_mutex_lock(&q->lock);
    while (!q->stop) {
        if (!q->pending) { pthread_cond_wait(&q->work, &q->lock); continue; }
        uint64_t current = q->generation;
        uint32_t id = q->pending, n = q->size;
        q->pending = 0;
        if (q->queued) {
            memcpy(q->scratch, q->queued, n);
            free(q->queued);
            q->queued = NULL;
        }
        q->running = true;
#ifdef RATTLE_HOT
        model_fn entry = q->entry;
#else
        uint64_t (*entry)(uint8_t *, uint64_t, uint32_t, uint32_t) = rattle_entry;
#endif
        pthread_mutex_unlock(&q->lock);
        uint64_t result = entry(q->scratch, WORK, id, n);
        pthread_mutex_lock(&q->lock);
        q->running = false;
        if (current != q->generation || q->stop) continue;
        q->completed = id;
        q->length = result && result <= CAP + 1 ? (uint32_t)result - 1 : UINT32_MAX;
        if (TEMP_FAILURE_RETRY(eventfd_write(q->ready, 1)) < 0 && errno != EAGAIN)
            ERROR("Cannot notify Android about a completed task");
    }
    pthread_mutex_unlock(&q->lock);
    return NULL;
}

static int deliver(int fd, int events, void *opaque) {
    (void)events;
    struct host *h = opaque;
    struct jobs *q = h->jobs;
    eventfd_t count;
    if (TEMP_FAILURE_RETRY(eventfd_read(fd, &count)) < 0) return 1;
    pthread_mutex_lock(&q->lock);
    uint32_t id = q->completed, n = q->length;
    q->completed = 0;
    if (id && n <= CAP) memcpy(h->model, q->scratch + CAP, n);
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
    if (pthread_cond_init(&q->work, NULL)) goto mutex;
    ALooper *looper = ALooper_forThread();
    if (ALooper_addFd(looper, q->ready, ALOOPER_POLL_CALLBACK, ALOOPER_EVENT_INPUT, deliver, h) != 1) goto cond;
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
uint32_t rattle_schedule(struct host *h, uint32_t id, uint32_t n) {
    if (n > CAP) return 0;
    if (!h->jobs && !id) return 1;
    if (!h->jobs) h->jobs = open_jobs(h);
    struct jobs *q = h->jobs;
    if (!q) return 0;
    pthread_mutex_lock(&q->lock);
    // WORK owns scratch only while the lock is released. The common idle
    // case needs a single copy and no 32 KiB permanent pending buffer.
    if (id && n && q->running && !q->queued) {
        q->queued = malloc(CAP);
        if (!q->queued) { pthread_mutex_unlock(&q->lock); return 0; }
    }
    if (!id || !q->running) {
        free(q->queued);
        q->queued = NULL;
    }
    ++q->generation;
    q->completed = 0;
    q->pending = id;
    q->size = n;
    if (id) {
#ifdef RATTLE_HOT
        q->entry = reload_entry(h);
#endif
        if (n) memcpy(q->running ? q->queued : q->scratch, h->model, n);
        pthread_cond_signal(&q->work);
    }
    pthread_mutex_unlock(&q->lock);
    return 1;
}

#ifdef RATTLE_HOT
bool jobs_busy(struct host *h) {
    struct jobs *q = h->jobs;
    if (!q) return false;
    pthread_mutex_lock(&q->lock);
    bool busy = q->pending || q->running || q->completed;
    if (!busy) q->entry = NULL;
    pthread_mutex_unlock(&q->lock);
    return busy;
}
#endif

void jobs_close(struct host *h) {
    struct jobs *q = h->jobs;
    if (!q) return;
    ALooper_removeFd(ALooper_forThread(), q->ready);
    pthread_mutex_lock(&q->lock);
    q->stop = true;
    pthread_cond_signal(&q->work);
    pthread_mutex_unlock(&q->lock);
    pthread_join(q->thread, NULL);
    pthread_cond_destroy(&q->work);
    pthread_mutex_destroy(&q->lock);
    close(q->ready);
    free(q->queued);
    free(q);
    h->jobs = NULL;
}
