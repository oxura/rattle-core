// SPDX-License-Identifier: Apache-2.0
// Linked only into `run android --hot`. ADB run-as drops a completed, read-only
// module into this app's private files directory. No network or exported receiver.
#include "activity.h"
#include "jobs.h"
#include "reload.h"
#include <dlfcn.h>
#include <elf.h>
#include <sys/system_properties.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/inotify.h>
#include <sys/stat.h>
#include <unistd.h>
#include <sys/mman.h>
#include <zlib.h>

extern uint64_t rattle_startup(uint8_t *, uint64_t, uint32_t, uint32_t);
#ifdef RATTLE_KIT
extern const char *rattle_channel(void);
#define RATTLE_CHANNEL rattle_channel()
#endif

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

// libndk_translation retains generated code even after dlclose. Reuse a
// bounded set of recent *immutable* libraries for undo/redo on that bridge.
// Native devices keep only the active generation. Never retain a Session.
enum { HISTORY = 16, HISTORY_BYTES = 8 << 20 };
struct module { void *library; int source; long size; };
struct history { struct module slots[HISTORY]; unsigned next; long bytes; };

static void evict(struct history *cache, struct module *m) {
    if (!m->library) return;
    dlclose(m->library);
    close(m->source);
    cache->bytes -= m->size;
    m->library = NULL;
}

// Only the loader's RELRO segment may have write permission. Mutable
// statics, TLS, extra load segments or an unfamiliar layout are a miss.
static bool immutable(int fd) {
    Elf64_Ehdr header;
    Elf64_Phdr segments[32];
    if (pread(fd, &header, sizeof header, 0) != sizeof header ||
        header.e_ident[EI_CLASS] != ELFCLASS64 || header.e_phentsize != sizeof *segments ||
        !header.e_phnum || header.e_phnum > 32) return false;
    ssize_t size = header.e_phnum * sizeof *segments;
    if (pread(fd, segments, size, header.e_phoff) != size) return false;
    Elf64_Phdr *rw = NULL, *ro = NULL;
    for (unsigned i = 0; i < header.e_phnum; ++i) {
        Elf64_Phdr *p = &segments[i];
        if (p->p_type == PT_TLS) return false;
        if (p->p_type == PT_GNU_RELRO) ro = p;
        if (p->p_type == PT_LOAD && (p->p_flags & PF_W)) {
            if (rw) return false;
            rw = p;
        }
    }
    return ro && rw && rw->p_vaddr == ro->p_vaddr && rw->p_memsz == ro->p_memsz;
}

static void remember(struct history *cache, struct generation *old) {
    struct stat info;
    if (!cache || !old->library || fstat(old->source, &info) || info.st_size > HISTORY_BYTES ||
        !immutable(old->source)) return;
    for (unsigned i = 0; i < HISTORY && cache->slots[cache->next].library; ++i)
        cache->next = (cache->next + 1) % HISTORY;
    evict(cache, &cache->slots[cache->next]);
    while (cache->bytes + info.st_size > HISTORY_BYTES) {
        cache->next = (cache->next + 1) % HISTORY;
        evict(cache, &cache->slots[cache->next]);
    }
    cache->slots[cache->next] = (struct module){old->library, old->source, info.st_size};
    cache->bytes += info.st_size;
    cache->next = (cache->next + 1) % HISTORY;
    old->library = NULL;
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
#ifdef __aarch64__
    char abi[PROP_VALUE_MAX];
    if (__system_property_get("ro.product.cpu.abi", abi) && !strcmp(abi, "x86_64"))
        h->history = calloc(1, sizeof *h->history);
#endif
    int fd = inotify_init1(IN_NONBLOCK | IN_CLOEXEC);
    if (fd < 0) return -1;
    if (inotify_add_watch(fd, h->app->activity->internalDataPath, IN_CLOSE_WRITE) < 0 ||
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
    if (h->history) {
        for (unsigned i = 0; i < HISTORY; ++i) evict(h->history, &h->history->slots[i]);
        free(h->history);
        h->history = NULL;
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

// Transport integrity, not authentication. This channel is restricted to
// run-as inside a debuggable APK. Never patch the live mapping in place.
static const char *unpack(struct generation *old, int packet, char *path, long *size, uint32_t crc) {
    const uint8_t *data = mmap(NULL, *size, PROT_READ, MAP_PRIVATE, packet, 0);
    if (data == MAP_FAILED) return "map failed";
    long length = *size;
    const char *error = "invalid delta";
    uint8_t *image = NULL;
    if (length < 12 || memcmp(data, "RTD1", 4)) {
        error = crc32(0, data, length) == crc ? NULL : "checksum mismatch";
        goto done;
    }
    uint32_t target, base;
    memcpy(&target, data + 4, 4);
    memcpy(&base, data + 8, 4);
    if (!target || target > 4u << 20 || length >= target) goto done;
    struct stat info;
    error = "base mismatch";
    if (!old->library || fstat(old->source, &info) || info.st_size <= 0 || info.st_size > 4 << 20) goto done;
    const uint8_t *previous = mmap(NULL, info.st_size, PROT_READ, MAP_PRIVATE, old->source, 0);
    if (previous == MAP_FAILED) goto done;
    if (crc32(0, previous, info.st_size) == base) {
        error = "invalid delta";
        image = malloc(target);
        uLongf bytes = target;
        if (image && uncompress(image, &bytes, data + 12, length - 12) == Z_OK && bytes == target) {
            for (uint32_t i = 0; i < target && i < info.st_size; ++i) image[i] ^= previous[i];
            error = crc32(0, image, target) == crc ? NULL : "checksum mismatch";
        }
    }
    munmap((void *)previous, info.st_size);
    if (error) goto done;
    // The output must not trigger a second input notification. The input
    // name has already been checked; keep the nonce and drop .wire only.
    error = "write failed";
    if (unlink(path)) goto done;
    memcpy(path + strlen(path) - strlen(".wire.so"), ".so", sizeof ".so");
    int fd = open(path, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0400);
    if (fd < 0) goto done;
    ssize_t written = write(fd, image, target);
    if (!close(fd) && written == target) { *size = target; error = NULL; }
done:
    munmap((void *)data, length);
    free(image);
    return error;
}

static const char *replace(struct host *h, char *path, long expected, uint32_t crc) {
    if (h->failed || h->editor.draft || jobs_busy(h)) return "busy";
    uint32_t viewport = rattle_entry((uint8_t *)h, VIEWPORT, 0, 0);
    if (!viewport) return "busy";
    struct stat info;
    if (lstat(path, &info) || !S_ISREG(info.st_mode) || info.st_uid != getuid() ||
        (info.st_mode & 0222) || info.st_size != expected) return "invalid file";
    int source = open(path, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    if (source < 0) return "invalid file";
    struct generation *old = (struct generation *)h->model;
    long wire = expected;
    const char *failure = unpack(old, source, path, &expected, crc);
    if (failure || wire != expected) {
        close(source);
        if (failure) return failure;
        source = open(path, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
        if (source < 0) return "invalid file";
    }
    if (old->library && identical(old->source, source, expected)) {
        close(source);
        return "ok";
    }
    void *handle = NULL;
    if (h->history) {
        for (unsigned i = 0; i < HISTORY; ++i) {
            struct module *m = &h->history->slots[i];
            if (!m->library || m->size != expected || !identical(m->source, source, expected)) continue;
            handle = m->library;
            m->library = NULL;
            h->history->bytes -= m->size;
            close(m->source);
            break;
        }
    }
    if (!handle) handle = dlopen(path, RTLD_NOW | RTLD_LOCAL);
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
        // database_open may have submitted part of a command batch before
        // a later request failed. No old jobs were live at the busy gate.
        // Retire the candidate's callbacks and code before dlclose.
        rattle_schedule(h, 0, 0);
        jobs_close(h);
        h->model = old->bytes;
        goto reject;
    }
    remember(h->history, old);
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
    const char *channel = RATTLE_CHANNEL;
    size_t prefix = strlen(channel);
    for (ssize_t i = 0; i < length;) {
        const struct inotify_event *ev = (const struct inotify_event *)(buf + i);
        i += sizeof *ev + ev->len;
        if (!ev->len || !(ev->mask & IN_CLOSE_WRITE)) continue;
        const char *name = ev->name;
        if (strncmp(name, channel, prefix)) continue;
        const char *hex = "0123456789abcdef";
        const char *id = name + prefix;
        if (strspn(id, hex) != 16 || id[16] != '-') continue;
        const char *nonce = id + 17;
        if (strspn(nonce, hex) != 16 || nonce[16] != '-') continue;
        char *end;
        long expected = strtol(nonce + 17, &end, 10);
        if (expected <= 0 || expected > 64 * 1024 * 1024 || *end != '-') continue;
        const char *checksum = end + 1;
        unsigned long crc = strtoul(checksum, &end, 10);
        if (end == checksum || crc > UINT32_MAX || strcmp(end, ".wire.so")) continue;
        char path[4096], ack[4096];
        if (snprintf(path, sizeof path, "%s/%s", dir, name) >= (int)sizeof path ||
            snprintf(ack, sizeof ack, "%s/%s%.16s.ack", dir, channel, id) >= (int)sizeof ack) continue;
        int reply = open(ack, O_WRONLY | O_NONBLOCK | O_CLOEXEC | O_NOFOLLOW);
        struct stat info;
        if (reply >= 0 && !fstat(reply, &info) && S_ISFIFO(info.st_mode)) {
            const char *error = replace(h, path, expected, (uint32_t)crc);
            changed |= !error;
            dprintf(reply, "%.16s %s\n", nonce, error ? error : "ok");
        }
        if (reply >= 0) close(reply);
        unlink(path);
    }
    return changed;
}
