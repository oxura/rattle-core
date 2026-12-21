// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <android_native_app_glue.h>
#include <android/choreographer.h>
#include <android/log.h>
#include <stdbool.h>
#include <stdint.h>

// One instance per android_main thread. Only the prefix through `bottom` is
// visible to Rattle. Neither the engine nor the model contains JNI handles.
struct host {
    void *engine;
    uint8_t *model;
    ANativeWindow *window;
    uint32_t width, height, dpi, font, dark, animate, now;
    int32_t left, bottom, top;
    struct android_app *app;
    AChoreographer *clock;
    bool pending, dirty, failed;
    JNIEnv *env;
    jobject resources, paint, medium, bitmap;
    jstring package;
};

#define ERROR(...) __android_log_print(ANDROID_LOG_ERROR, "Rattle", __VA_ARGS__)
bool init_masks(struct host *h);
void settings(struct host *h);
