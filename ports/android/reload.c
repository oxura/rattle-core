// SPDX-License-Identifier: Apache-2.0
// Linked only into `run android --hot`. ADB run-as drops a completed, read-only
// module into this app's private files directory. No network or exported receiver.
#include "activity.h"
#include "jobs.h"
#include "reload.h"
#include <dlfcn.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/inotify.h>
#include <sys/stat.h>
#include <unistd.h>

extern uint64_t rattle_startup(uint8_t *, uint64_t, uint32_t, uint32_t);

enum { SAVE = 4, CLOSE = 5, CONFIG = 6, RESTORE = 24, VIEWPORT = 18, ADOPT = 19 };

// Only the model owns these bytes. No typed value, callback, static pointer
// or heap allocation can be carried across generations by the platform.
struct generation {
    _Alignas(16) uint8_t bytes[81920];
    model_fn entry;
    void *library;
    int source;
};

model_fn reload_entry(struct host *h) {
    return ((struct generation *)h->model)->entry;
}

uint64_t rattle_model(uint8_t *p, uint64_t op, uint32_t token, uint32_t value) {
    return ((struct generation *)p)->entry(p, op, token, value);
}

static void release(struct generation *gen) {
    gen->entry(gen->bytes, CLOSE, 0, 0);
    if (gen->library) {
        dlclose(gen->library);
        close(gen->source);
    }
    free(gen);
}

int reload_start(struct host *h) {
    struct generation *initial = calloc(1, sizeof *initial);
    if (!initial) return -1;
    initial->entry = rattle_startup;
    h->model = initial->bytes;
    int fd = inotify_init1(IN_NONBLOCK | IN_CLOEXEC);
    if (fd < 0) return -1;
    if (inotify_add_watch(fd, h->app->activity->internalDataPath, IN_MOVED_TO) < 0 ||
        ALooper_addFd(ALooper_forThread(), fd, LOOPER_ID_USER, ALOOPER_EVENT_INPUT, NULL, NULL) != 1) {
        close(fd);
        return -1;
    }
    return fd;
}

void reload_stop(struct host *h, int fd) {
    if (fd >= 0) {
        ALooper_removeFd(ALooper_forThread(), fd);
        close(fd);
    }
    // The ordinary STOP event already closed the session.
    struct generation *gen = (struct generation *)h->model;
    if (gen && gen->library) {
        dlclose(gen->library);
        close(gen->source);
    }
    free(gen);
}

// Keep just the accepted module's read-only descriptor. In particular a
// comment edit must not create another native-bridge translation. The
// original filename is already unlinked; compare the full bytes, not a
// build ID (the fast debug linker may deliberately use a constant ID).
static bool identical(int current, int incoming, long size) {
    struct stat old;
    if (fstat(current, &old) || old.st_size != size) return false;
    uint8_t a[4096], b[4096];
    for (long pos = 0; pos < size; pos += sizeof a) {
        ssize_t n = size - pos < (long)sizeof a ? size - pos : (long)sizeof a;
        if (pread(current, a, n, pos) != n || pread(incoming, b, n, pos) != n || memcmp(a, b, n)) return false;
    }
    return true;
}

static const char *replace(struct host *h, const char *path, long expected) {
    if (h->failed || h->editor.draft || jobs_busy(h)) return "busy";
    uint32_t viewport = rattle_entry((uint8_t *)h, VIEWPORT, 0, 0);
    if (!viewport) return "busy";
    struct stat info;
    if (lstat(path, &info) || !S_ISREG(info.st_mode) || info.st_uid != getuid() ||
        (info.st_mode & 0222) || info.st_size != expected) return "invalid file";
    int source = open(path, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    if (source < 0) return "invalid file";
    struct generation *old = (struct generation *)h->model;
    if (old->library && identical(old->source, source, expected)) {
        close(source);
        return "ok";
    }
    void *handle = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!handle) {
        close(source);
        ERROR("Cannot open hot model: %s", dlerror());
        return "load failed";
    }
    model_fn entry = (model_fn)dlsym(handle, "rattle_reload_v1");
    struct generation *next = entry ? calloc(1, sizeof *next) : NULL;
    if (!next) {
        close(source);
        dlclose(handle);
        return "missing entry or insufficient memory";
    }
    next->entry = entry;
    next->library = handle;
    next->source = source;
    const char *error = "configuration changed";
    if (old->entry(old->bytes, CONFIG, 0, 0) != entry(next->bytes, CONFIG, 0, 0)) goto reject;
    uint64_t size = old->entry(old->bytes, SAVE, 0, 0);
    error = "snapshot failed";
    if (size < 4 || size > 65536) goto reject;
    memcpy(next->bytes, old->bytes, size);
    uint64_t frame = entry(next->bytes, RESTORE, viewport, size);
    error = "incompatible snapshot or invalid view";
    if (!frame || frame > 65536) goto reject;
    // The looper is the sole owner. ADOPT parses into a detached page and
    // publishes it only after validating all rows, controls and overlays.
    h->model = next->bytes;
    if (!rattle_entry((uint8_t *)h, ADOPT, (uint32_t)frame, 0)) {
        h->model = old->bytes;
        goto reject;
    }
    release(old);
    return NULL;
reject:
    release(next);
    return error;
}

bool reload_receive(struct host *h, int fd) {
    _Alignas(struct inotify_event) char buf[4096];
    ssize_t length = read(fd, buf, sizeof buf);
    bool changed = false;
    const char *dir = h->app->activity->internalDataPath;
    for (ssize_t i = 0; i < length;) {
        const struct inotify_event *ev = (const struct inotify_event *)(buf + i);
        i += sizeof *ev + ev->len;
        if (!ev->len || !(ev->mask & IN_MOVED_TO)) continue;
        const char *name = ev->name;
        if (strncmp(name, RATTLE_CHANNEL, sizeof(RATTLE_CHANNEL)-1)) continue;
        const char *hex = "0123456789abcdef";
        const char *id = name + sizeof(RATTLE_CHANNEL) - 1;
        if (strspn(id, hex) != 16 || id[16] != '-') continue;
        const char *nonce = id + 17;
        if (strspn(nonce, hex) != 16 || nonce[16] != '-') continue;
        char *end;
        long expected = strtol(nonce + 17, &end, 10);
        if (expected <= 0 || expected > 64 * 1024 * 1024 || strcmp(end, ".so")) continue;
        char path[4096], ack[4096];
        if (snprintf(path, sizeof path, "%s/%s", dir, name) >= (int)sizeof path ||
            snprintf(ack, sizeof ack, "%s/" RATTLE_CHANNEL "%.16s.ack", dir, id) >= (int)sizeof ack) continue;
        int reply = open(ack, O_WRONLY | O_NONBLOCK | O_CLOEXEC | O_NOFOLLOW);
        struct stat info;
        if (reply >= 0 && !fstat(reply, &info) && S_ISFIFO(info.st_mode)) {
            const char *error = replace(h, path, expected);
            changed |= !error;
            dprintf(reply, "%.16s %s\n", nonce, error ? error : "ok");
        }
        if (reply >= 0) close(reply);
        unlink(path);
    }
    return changed;
}
