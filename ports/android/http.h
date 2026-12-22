// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <stdint.h>

// The first response byte, shared with sdk/ui/src/http.rt. Errors have no payload.
enum { HTTP_BODY, HTTP_FILE, HTTP_INVALID, HTTP_NETWORK, HTTP_TIMEOUT, HTTP_TOO_LARGE,
       HTTP_STORAGE, HTTP_DISABLED };

#ifdef RATTLE_HTTP
#include <jni.h>
#include <pthread.h>
#include <stdatomic.h>

struct jobs;
struct http_job {
    JavaVM *vm;
    char *files;
    struct jobs *queue;
    pthread_mutex_t *lock;
    pthread_cond_t *wake;
    atomic_bool cancelled;
};

// The worker owns both halves of scratch. A deadline can publish a one-byte
// error under the queue lock even while Android is still unwinding a call.
uint32_t http_run(struct http_job *job, uint8_t *scratch, uint32_t length);
void jobs_timeout(struct jobs *queue);
#endif
