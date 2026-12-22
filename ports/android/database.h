// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <stdint.h>

struct host;

// Called only by the NativeActivity looper. -2 permits legacy snapshot
// import; -1 is a hard failure and must never fall back to stale data.
int64_t database_load(struct host *h);
int database_store(struct host *h, uint32_t size);
void database_close(struct host *h);
