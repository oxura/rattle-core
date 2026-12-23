// SPDX-License-Identifier: Apache-2.0
// Compile each side of this ABI once, not once per project. The app DSO
// imports the runtime through DT_NEEDED, with no dependency on the NDK at
// app build time. The only application-specific code is Rattle's model.
#include <android/native_activity.h>
#include <stdint.h>
#include <unistd.h>

typedef uint64_t (*entry)(uint8_t *, uint64_t, uint32_t, uint32_t);
struct application { entry model; const char *channel; };

#if defined(RATTLE_UPDATE)
extern uint64_t rattle_startup(uint8_t *, uint64_t, uint32_t, uint32_t);
JNIEXPORT uint64_t rattle_reload_v1(uint8_t *p, uint64_t op, uint32_t key, uint32_t value) {
    return rattle_startup(p, op, key, value);
}
#elif defined(RATTLE_APP)
extern void rattle_activate(ANativeActivity *, void *, size_t, const struct application *);
#ifdef RATTLE_HOT
extern uint64_t rattle_startup(uint8_t *, uint64_t, uint32_t, uint32_t);
// A private, random channel name supplied as a binary linker input.
extern const char _binary_channel_start[];
static const struct application app = {rattle_startup, _binary_channel_start};
#else
extern uint64_t rattle_model(uint8_t *, uint64_t, uint32_t, uint32_t);
static const struct application app = {rattle_model, NULL};
#endif
JNIEXPORT void ANativeActivity_onCreate(ANativeActivity *a, void *state, size_t bytes) {
    rattle_activate(a, state, bytes, &app);
}
#else
#include <stdlib.h>
extern ANativeActivity_createFunc rattle_begin;
static const struct application *current;

// NativeActivity invokes this on the UI thread before spawning the looper.
// Recreation reuses the same immutable entry table in the same process.
JNIEXPORT void rattle_activate(ANativeActivity *a, void *state, size_t bytes, const struct application *app) {
    if (!current) current = app;
    else if (current != app) abort();
    rattle_begin(a, state, bytes);
}

// Keep the model's platform imports explicit. Only this host, not application
// code, links directly against Android's libc and graphics libraries.
JNIEXPORT ssize_t __wrap_write(int fd, const void *bytes, size_t n) { return write(fd, bytes, n); }
#ifdef RATTLE_HOT
const char *rattle_channel(void) { return current->channel; }
uint64_t rattle_startup(uint8_t *p, uint64_t op, uint32_t key, uint32_t value) {
#else
uint64_t rattle_model(uint8_t *p, uint64_t op, uint32_t key, uint32_t value) {
#endif
    return current->model(p, op, key, value);
}
#endif
