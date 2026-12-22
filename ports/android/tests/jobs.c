// SPDX-License-Identifier: Apache-2.0
// Static Bionic: manually poll the real worker eventfds instead of an Android
// looper. Use the same hot model indirection and callbacks as NativeActivity.
#define RATTLE_HOT 1
#define RATTLE_MANUAL_POLL 1
#define RATTLE_CHANNEL "jobs-"
#include "../activity.h"
#include <assert.h>
#include <poll.h>
#include <semaphore.h>
#include <stdio.h>
#include <sys/mman.h>
#undef ERROR
#define ERROR(...) fprintf(stderr, __VA_ARGS__)
#include "../jobs.c"
#include "../reload.c"

static struct generation model = { .entry = rattle_entry };
static struct host host = { .model = model.bytes };
static sem_t started[15], cancelled[15], release_old;
static unsigned delivered, last;

static unsigned word(const uint8_t *p) {
    uint32_t value;
    memcpy(&value, p, sizeof value);
    return value;
}

static void take(sem_t *s) { assert(!TEMP_FAILURE_RETRY(sem_wait(s))); }

void job_checkpoint(uint32_t id, uint32_t stopped) {
    assert(id < 15);
    assert(!sem_post(stopped ? &cancelled[id] : &started[id]));
    if (!stopped) return;
    // Keep a retiring worker alive while the looper handles other results.
    if (id == 1) take(&release_old);
    // Teardown must signal both workers before trying to join the first.
    if (id == 13) take(&cancelled[14]);
}

void job_result(struct host *h, uint32_t id, uint32_t n) {
    assert(rattle_model(h->model, 18, id, n));
    assert(rattle_model(h->model, SAVE, 0, 0) == 12);
    last = word(h->model + 8);
    ++delivered;
}

static void press(uint32_t token) {
    assert(rattle_model(host.model, 1, token, 0));
    for (unsigned i = 0; i < 4; ++i) {
        uint64_t command = rattle_model(host.model, 27, i, 0);
        if (!command) break;
        uint32_t id = command & JOB_TOKEN;
        uint32_t size = id ? rattle_model(host.model, 16, id, 0) : 1;
        assert(size && rattle_schedule(&host, command, size - 1));
    }
}

static void ready(unsigned lane) {
    struct pollfd event = { .fd = host.jobs[lane]->ready, .events = POLLIN };
    assert(TEMP_FAILURE_RETRY(poll(&event, 1, 3000)) == 1 && event.revents == POLLIN);
}

static void receive(unsigned lane, unsigned expected) {
    ready(lane);
    unsigned before = delivered;
    struct jobs *q = host.jobs[lane];
    deliver(q->ready, 0, q);
    if (expected) assert(delivered == before + 1 && last == expected);
    else assert(delivered == before);
}

static void plain_work(void) {
    // Old model-only callers own exactly 64 KiB. Make any attempt to read
    // a cancellation attachment on an ordinary WORK a deterministic fault.
    size_t size = 2 * JOB_CAP;
    uint8_t *p = mmap(NULL, 2 * size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(p != MAP_FAILED && !mprotect(p + size, size, PROT_NONE));
    p[0] = 2;
    p[4] = 3;
    assert(rattle_entry(p, WORK, 3, 8) == 5 && word(p + JOB_CAP) == 203);
    assert(!rattle_entry(p, WORK, 3, JOB_CAP + 1));
    assert(!munmap(p, 2 * size));
}

int main(void) {
    plain_work();
    assert(!sem_init(&release_old, 0, 0));
    for (unsigned i = 0; i < 15; ++i) {
        assert(!sem_init(&started[i], 0, 0));
        assert(!sem_init(&cancelled[i], 0, 0));
    }
    unsigned n = rattle_model(host.model, 0, (100 << 16) | 327, 0), token = 0;
    for (unsigned i = 0; i + 11 <= n; i += 11 + host.model[i + 9] + 256 * host.model[i + 10])
        if (word(host.model + i + 1) == 1 && host.model[i] == 33) token = word(host.model + i + 5);
    assert(token);
    press(token);
    take(&started[1]);
    take(&started[2]);
    ready(2);
    ready(3);
    assert(jobs_busy(&host));
    press(token);
    take(&cancelled[1]);
    take(&cancelled[2]);
    receive(3, 0);   // cancelled after HTTP completion but before delivery
    receive(2, 103); // unrelated group with the same low 16 bits
    receive(1, 205); // fresh group member submitted after cancellation
    receive(5, 607); // device lane, disabled in this build
    assert(jobs_busy(&host));
    assert(!sem_post(&release_old));
    receive(0, 201); // same id, new snapshot and group, fresh token
    assert(!jobs_busy(&host));

    press(token);
    take(&started[7]);
    take(&started[8]);
    ready(4);
    ready(5);
    // Queue behind a completed but unacknowledged DB operation. Neither a
    // new command nor page teardown may supersede any of the three replies.
    for (unsigned id = 11; id <= 12; ++id) assert(rattle_schedule(&host, DB_JOB | (4 << 24) | id, 0));
    press(token);
    take(&cancelled[8]); // explicit lane cancellation
    assert(rattle_schedule(&host, 0, 0));
    take(&cancelled[7]); // leaving the owning page
    receive(5, 0);
    receive(4, 1002);
    receive(4, 1102);
    assert(jobs_busy(&host));
    receive(4, 1202);

    press(token);
    take(&started[13]);
    take(&started[14]);
    jobs_close(&host);
    take(&cancelled[13]);
    assert(!jobs_busy(&host) && delivered == 7);
    assert(rattle_model(host.model, CLOSE, 0, 0));
    return 0;
}
