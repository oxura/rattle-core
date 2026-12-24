// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <android_native_app_glue.h>
#include <android/choreographer.h>
#include <android/log.h>
#include <stdbool.h>
#include <stdint.h>
#include <sys/eventfd.h>
#include "editor.h"

// One instance per android_main thread. Only the prefix through `locale` is
// visible to Rattle. Neither the engine nor the model contains JNI handles.
struct host {
    void *engine;
    uint8_t *model;
    ANativeWindow *window;
    uint32_t width, height, dpi, font, dark, animate, now;
    int32_t left, bottom, top;
    int32_t pointer, other, other_x, other_y, change;
    uint32_t rtl, locale;
    struct android_app *app;
    AChoreographer *clock;
    bool pending, dirty, failed, first_frame;
    uint32_t last_frame;
    JNIEnv *env;
    jobject resources, paint, medium, bitmap;
    // Render-thread locals, never shared with workers or the Activity.
    jobject scratch, canvas;
    int capacity_w, capacity_h, upload_w, upload_h;
    jstring package;
    struct editor editor;
    struct jobs *jobs[6];
#ifdef RATTLE_HOT
    struct history *history;
#endif
#ifdef RATTLE_DEVICE
    void *device;
#if RATTLE_DEVICE & 32
    int access_fd;
    bool access_enabled;
    uint32_t access_serial;
    jmethodID publish;
#endif
#endif
#ifdef RATTLE_SQLITE
    jobject database;
    bool legacy;
#endif
#ifdef RATTLE_NATIVE_TEXT
    struct text *text;
    const uint8_t *pixels;
    int stride, rows;
#endif
};

#define IMAGE_READY (LOOPER_ID_USER + 2)
#define ERROR(...) __android_log_print(ANDROID_LOG_ERROR, "Rattle", __VA_ARGS__)
extern uint64_t rattle_entry(uint8_t *, uint64_t, uint32_t, uint32_t);
bool init_masks(struct host *h);
void trim_masks(struct host *h);
void settings(struct host *h);
#ifdef RATTLE_NATIVE_TEXT
uint64_t text_mask(struct host *h, const uint8_t *bytes, unsigned n, int style, float px, int width);
void release_text(struct host *h);
#endif
