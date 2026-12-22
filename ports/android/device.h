// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct host;

// The render looper owns one replaceable device request. Zero cancels.
uint32_t device_request(struct host *h, uint32_t id, uint32_t n);
bool device_busy(struct host *h);
void device_close(struct host *h);

// Image decoder thread; returns an owned descriptor for a private photo only.
int device_photo(const char *files, const char *name);
