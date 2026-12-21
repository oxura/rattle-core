// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <android/native_activity.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

struct host;
struct editor {
    int fd;
    bool resumed;
    _Atomic(struct draft *) draft;
    atomic_bool submitted;
    // Only the UI thread touches the panel or its children.
    jobject panel, actions, field;
    jmethodID showing, checked;
    bool request_ime;
};

// UI thread: attach on resume, detach before the glue's destroy handshake.
void editor_resume(struct host *h);
void editor_pause(struct host *h);
void editor_detach(struct host *h);

// App thread. Strings and limits are lengths in ordinary UTF-8 bytes.
// Bounds are x, y, width, height in physical pixels relative to the content.
bool rattle_edit(struct host *h, uint32_t token, const uint8_t *title, uint32_t title_n,
                 const uint8_t *value, uint32_t value_n, uint32_t limit, uint32_t search,
                 const int32_t *bounds);
int editor_deliver(struct host *h);
void editor_release(struct host *h);
