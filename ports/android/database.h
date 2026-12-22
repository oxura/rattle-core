// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <jni.h>
#include <stdbool.h>
#include <stdint.h>

struct host;

// Called only by the NativeActivity looper. -2 permits legacy snapshot
// import; -1 is a hard failure and must never fall back to stale data.
// Before restoring older Android instance state, opt into legacy import
// only when no durable database exists. Corruption is never absence.
bool database_missing(struct host *h);
int64_t database_load(struct host *h);
int database_store(struct host *h, uint32_t size);
void database_close(struct host *h);
bool database_open(struct host *h);

// The worker borrows the VM and a global database reference until joined.
// The request and response occupy separate halves of the job buffer.
uint32_t database_run(JavaVM *vm, jobject database, uint8_t *scratch, uint32_t n);
