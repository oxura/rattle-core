// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct host;
struct generation;
uint64_t reload_call(const struct generation *, uint8_t *, uint64_t, uint32_t, uint32_t);
int reload_start(struct host *h);
void reload_stop(struct host *h, int fd);
bool reload_receive(struct host *h, int fd);
bool jobs_busy(struct host *h);
