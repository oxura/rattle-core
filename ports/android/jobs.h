// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <stdint.h>

struct host;
enum { JOB_CAP = 32768 };
#define HTTP_JOB (UINT32_C(1) << 31)

#define DB_JOB (UINT32_C(1) << 30)
#define DEVICE_JOB (UINT32_C(1) << 29)
#define JOB_TOKEN 0xffffffu

// High bits: kind, lane, cancellation. Zero cancels page-scoped jobs.
uint32_t rattle_schedule(struct host *h, uint32_t id, uint32_t n);
void jobs_close(struct host *h);
void job_result(struct host *h, uint32_t token, uint32_t n);
