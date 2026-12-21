// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <android/native_activity.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

struct host;
struct editor {
    int fd;
    _Atomic(struct draft *) draft;
    atomic_bool submitted;
    jobject handler;           // Global; only the UI thread reads its mailbox.
    jobject dialog, field;     // UI thread only.
    jobject looper;            // App thread local reference.
};

// UI thread: attach after the glue's start handshake; detach before destroy.
void editor_attach(struct host *h);
void editor_collect(struct host *h, bool interactive);
void editor_detach(struct host *h);

// App thread. Strings and limits are lengths in ordinary UTF-8 bytes.
bool rattle_edit(struct host *h, uint32_t token, const uint8_t *title, uint32_t title_n,
                 const uint8_t *value, uint32_t value_n, uint32_t limit, uint32_t search);
int editor_deliver(struct host *h);
void editor_release(struct host *h);
