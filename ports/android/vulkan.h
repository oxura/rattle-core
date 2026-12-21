// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <stdint.h>

struct host;
void *rattle_vk_open(struct host *h);
void rattle_vk_close(void *ctx);
uint64_t rattle_vk_present(void *ctx);
int32_t rattle_vk_upload(void *ctx, int32_t x, int32_t y, int32_t w, int32_t h,
                         const uint8_t *alpha, int32_t stride);
uint64_t rattle_vk_submit(void *ctx, const uint32_t *commands, uint32_t byte_count);
