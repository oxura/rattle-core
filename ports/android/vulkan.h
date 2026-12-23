// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <stdint.h>

struct host;
void *rattle_vk_prepare(void);
int32_t rattle_vk_open(void *ctx, struct host *h);
int32_t rattle_vk_detach(void *ctx);
#define PHOTO_SLOTS 12
int32_t rattle_vk_photo(void *ctx, unsigned index, unsigned w, unsigned h, const void *pixels);
void rattle_vk_release_photo(void *ctx, unsigned index);
uint32_t rattle_vk_age(void *ctx);
void rattle_vk_close(void *ctx);
uint64_t rattle_vk_present(void *ctx);
int32_t rattle_vk_upload(void *ctx, int32_t x, int32_t y, int32_t w, int32_t h,
                         const uint8_t *alpha, int32_t stride);
uint64_t rattle_vk_submit(void *ctx, const uint32_t *commands, uint32_t byte_count);
