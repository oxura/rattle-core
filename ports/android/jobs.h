// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <stdint.h>

struct host;
uint32_t rattle_schedule(struct host *h, uint32_t id, uint32_t n);
void jobs_close(struct host *h);
void job_result(struct host *h, uint32_t token, uint32_t n);
