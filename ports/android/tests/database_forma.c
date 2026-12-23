// SPDX-License-Identifier: Apache-2.0
// Static ARM64 model against the Android backend's SQL. Generate and
// verify the exchange stream one batch at a time, even for a million rows.
#include <stdlib.h>
#include <time.h>
#include <malloc.h>
#include "probe.h"

enum { PHONE = (100 << 16) | 327, TABLET = (120 << 16) | 580, DB_OPEN = 26, COMMAND = 27 };
#define press(key) send_event(PRESS, token_for(key), 0)
#define label(text) memmem(session, frame, text, strlen(text))

static uint32_t dispatch(void) {
    uint32_t command = send_event(COMMAND, 0, 0);
    if (!(command & (1u << 30))) return 0;
    uint32_t token = command & 0xffffff, n = send_event(16, token, 0) - 1;
    if (n > 32768 || !fwrite(&n, sizeof n, 1, stdout) || fwrite(session, 1, n, stdout) != n) return 0;
    return fflush(stdout) ? 0 : token;
}

static uint64_t receive(uint32_t token) {
    uint32_t n;
    if (!token || !fread(&n, sizeof n, 1, stdin) || n > 32768 || fread(session, 1, n, stdin) != n) return 0;
    return send_event(18, token, n);
}

static uint64_t complete(void) { return receive(dispatch()); }
static uint32_t document(int expected) {
    uint32_t command = send_event(COMMAND, 0, 0);
    if (command >> 24 != 0x25) return 0;
    uint32_t token = command & 0xffffff;
    if (!send_event(16, token, 0) || !frame || session[0] != expected) return 0;
    return token;
}

static uint32_t hash(uint32_t value, const uint8_t *p, unsigned n) {
    while (n--) value = (value ^ *p++) * 16777619u;
    return value;
}

// Measure allocator-owned bytes, not QEMU mappings or the host driver's
// SQLite heap. malloc_usable_size includes the allocator's size rounding.
static size_t live_bytes, peak_bytes;
extern void *__real_rattle_alloc(size_t, size_t);
extern void *__real_rattle_realloc(void *, size_t, size_t, size_t);
extern void __real_rattle_free(void *);
static void track(void *p, size_t old) {
    if (!p) return;
    live_bytes = live_bytes - old + malloc_usable_size(p);
    if (peak_bytes < live_bytes) peak_bytes = live_bytes;
}
void *__wrap_rattle_alloc(size_t size, size_t align) {
    void *p = __real_rattle_alloc(size, align);
    track(p, 0);
    return p;
}
void *__wrap_rattle_realloc(void *block, size_t old, size_t size, size_t align) {
    size_t before = block ? malloc_usable_size(block) : 0;
    void *p = __real_rattle_realloc(block, old, size, align);
    track(p, before);
    return p;
}
void __wrap_rattle_free(void *p) {
    if (p) live_bytes -= malloc_usable_size(p);
    __real_rattle_free(p);
}

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static int exercise(void) {
    uint32_t count;
    CHECK(fread(&count, sizeof count, 1, stdin) == 1 && count >= 64);
    CHECK(send_event(OPEN, PHONE, 0) && send_event(DB_OPEN, 0, 0) && complete());
    // A truncated stream staged a valid row, but must publish nothing.
    CHECK(press(12) && press(51));
    uint32_t first = document(12);
    CHECK(first);
    session[0] = 13;
    unsigned bad = sprintf((char *)session + 1, "Forma/1\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\n"
                           "1\t20240101\tJPY\tChecking\tIncome\t1000\tPrivate\n");
    CHECK(send_event(18, first, bad + 1) && complete());
    CHECK((first = document(13)));
    session[0] = 13;
    CHECK(send_event(18, first, 1) && (first = document(16)));
    session[0] = 0;
    CHECK(send_event(18, first, 1) && label("Nothing was imported"));
    CHECK(press(2) && complete() && press(12) && label("0 records") && press(51));
    uint32_t token = document(12), checksum = 2166136261u, all, expected;
    CHECK(token);
    double start = now();
    uint32_t i = 0, bytes = 0;
    while (i < count) {
        session[0] = 13;
        unsigned n = 1, lines = 0;
        if (!i) {
            n += sprintf((char *)session + n, "Forma/1\t30\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\n");
            lines++;
        }
        while (i < count && lines++ < 64) {
            ++i;
            const char *kind = i % 2 ? "Income" : "Food";
            n += sprintf((char *)session + n, "%u\t20240229\tUSD\tChecking\t%s\t%d\t%s %u\n",
                         i, kind, i % 2 ? 2 : 1, i == 2 ? "Café" : "Shop", i);
        }
        checksum = hash(checksum, session + 1, n - 1);
        bytes += n - 1;
        CHECK(send_event(18, token, n) && complete());
        CHECK((token = document(13)) != 0);
    }
    session[0] = 13;
    unsigned n = sprintf((char *)session + 1, "End\t%u\t%u\n", count, checksum);
    all = hash(checksum, session + 1, n);
    expected = bytes + n;
    CHECK(send_event(18, token, n + 1) && (token = document(13)));
    session[0] = 13;
    CHECK(send_event(18, token, 1) && complete() && label("Restored records"));
    double loaded = now();
    CHECK(!token_for(51) && press(50) && (token = document(14)));
    session[0] = 0;
    CHECK(send_event(18, token, 1));
    bytes = 0;
    checksum = 2166136261u;
    for (i = 0; i < count; i += 64) {
        CHECK(complete() && (token = document(15)) && frame > 2);
        bytes += frame - 2;
        checksum = hash(checksum, session + 1, frame - 2);
        session[0] = 0;
        CHECK(send_event(18, token, 1));
    }
    CHECK(bytes == expected && checksum == all && (token = document(16)));
    session[0] = 0;
    CHECK(send_event(18, token, 1) && label("Export complete"));
    double exported = now();
    CHECK(press(1) && press(4) && complete());
    char latest[40];
    sprintf(latest, "Shop %u", count);
    CHECK(label(latest) && press(18) && complete() && !label(latest));
    CHECK(press(17) && complete() && label(latest));
    CHECK(press(21) && complete() && label(latest));
    CHECK(press(18) && complete() && press(16) && complete() && label(latest));
    CHECK(submit(token_for(13), "café") && press(14) && complete() && label("Café 2"));
    CHECK(press(100) && submit(token_for(30), "3") && press(31) && complete() && label("USD 0.03"));
    CHECK(press(1) && press(11) && label("Over by"));
    CHECK(press(60) && submit(token_for(30), "0") && press(31) && complete() && label("no limit"));
    CHECK(press(1) && press(7) && submit(token_for(35), "20241015") && submit(token_for(30), "13"));
    CHECK(press(31));
    // NativeActivity dispatches immediately; only the reply crosses reflow.
    uint32_t transfer = dispatch();
    CHECK(transfer && send_event(31, TABLET, 0) && !send_event(COMMAND, 0, 0));
    CHECK(send_event(SAVE, 0, 0) && frame < 512);
    uint8_t pending[512];
    uint32_t size = frame;
    memcpy(pending, session, size);
    CHECK(receive(transfer) && label("USD 0.13"));
    unsigned stale = token_for(7);
    CHECK(send_event(31, PHONE | (1u << 31), 0) && label("USD 0.13") && token_for(7) != stale);
    CHECK(!send_event(PRESS, stale, 0));
    memcpy(session, pending, size);
    CHECK(send_event(OPEN, TABLET, size) && label("Interrupted"));
    CHECK(press(2) && complete() && label("USD 0.13"));
    CHECK(press(41) && label("EUR 0.00") && press(8) && submit(token_for(34), "Salary"));
    CHECK(submit(token_for(35), "20241101") && submit(token_for(30), "200") && press(31) && complete());
    CHECK(label("EUR 2.00") && press(9) && press(21) && submit(token_for(34), "Train"));
    CHECK(submit(token_for(35), "20241102") && submit(token_for(30), "50") && press(31) && complete());
    CHECK(label("EUR 1.50") && press(40) && label("USD 0.13"));
    CHECK(send_event(CLOSE, 0, 0) && live_bytes == 0);
    fprintf(stderr, "Rattle model peak heap: %zu bytes\n", peak_bytes);
    fprintf(stderr, "%u rows: import %.3fs, export %.3fs, %u verified bytes, pending snapshot %u bytes\n",
            count, loaded-start, exported-loaded, bytes, size);
    return 0;
}
