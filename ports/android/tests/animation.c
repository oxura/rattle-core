// SPDX-License-Identifier: Apache-2.0
// Observe packed scene instances and compositor commands at the Vulkan FFI.
#include <assert.h>
#include <time.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../activity.h"

static struct host h = {.width = 628, .height = 720, .dpi = 160, .font = 100, .animate = 1,
                        .other = -1, .left = 5, .bottom = 7, .now = UINT32_MAX - 30};
static struct sample {
    float shift, x, fill;
    unsigned alpha, fade, captured, reused, clip, unclipped, backdrops, copies;
    unsigned retained_page, route;
    float top, height, marker, tile, shared_x, shared_y;
    unsigned alpha_a, alpha_b;
} frame;

void *rattle_assets(struct host *host) { return host->app; }
int64_t rattle_snapshot(struct host *host, int mode, unsigned size, unsigned scroll) {
    assert(host == &h && !mode && !size && !scroll);
    return 0;
}
unsigned rattle_schedule(struct host *host, uint64_t command, unsigned n) {
    assert(host == &h && !command && !n);
    return 1;
}
static unsigned editor_token;
bool rattle_edit(struct host *host, uint32_t token, const uint8_t *title, uint32_t tn, const uint8_t *value,
                 uint32_t n, uint32_t limit, uint32_t mode, const int32_t *bounds) {
    assert(host == &h);
    if (mode == 11) {
        assert(tn == 6 && !memcmp(title, "Amount", tn) && limit == 16);
        assert(n == 5 && !memcmp(value, "12.50", n) && bounds[8] == 1);
        assert(bounds[6] == -1 && bounds[7] == -1);
    } else {
        assert(tn == 4 && !memcmp(title, "Note", tn));
        assert(limit == 64 && mode == 2 && n == 20 && !memcmp(value, "ab𐐀مرحبا\nend", n));
        assert(bounds[6] == 2 && bounds[7] == 9); // non-BMP letter takes two UTF-16 units
    }
    editor_token = token;
    return true;
}
static unsigned allocations, progress;
extern void *__real_rattle_alloc(size_t, size_t);
extern void *__real_rattle_realloc(void *, size_t, size_t, size_t);
void *__wrap_rattle_alloc(size_t size, size_t align) {
    ++allocations;
    return __real_rattle_alloc(size, align);
}
void *__wrap_rattle_realloc(void *ptr, size_t old, size_t size, size_t align) {
    ++allocations;
    return __real_rattle_realloc(ptr, old, size, align);
}
static unsigned masks, photos;
static bool ready;
void *rattle_images(struct host *host) { assert(host == &h); return host; }
void rattle_images_close(void *p) { assert(p == &h); }
void rattle_images_presented(void *p) { assert(p == &h); }
uint64_t rattle_photo(void *p, uint64_t, const uint8_t *name, unsigned n) {
    assert(p == &h && n == 4 && !memcmp(name, "lake", n));
    return ready ? 1 : 0;
}
uint64_t rattle_mask(struct host *host, const uint8_t *s, unsigned n, unsigned style, int width) {
    if (style & (1u << 31)) {
        assert((style & (1u << 30)) && n == 53);
        progress = (style >> 14) & 16383;
        return ((uint64_t)(style & 16383) << 16) | (unsigned)width;
    }
    assert(host == &h && n == 8 && !memcmp(s, "Shipping", 8));
    ++masks;
    unsigned w = h.font == 100 ? 60 : 75;
    return (10u << 16) | (width < (int)w ? (unsigned)width : (UINT64_C(1) << 62) | w);
}
int rattle_upload(struct host *host, uint64_t, int, int) { return host == &h; }

void *rattle_vk_prepare(void) { return &h; }
int32_t rattle_vk_open(void *ctx, struct host *host) { return ctx == host && host == &h; }
int32_t rattle_vk_detach(void *ctx) { return ctx == &h; }
void rattle_vk_close(void *ctx) { assert(ctx == &h); }
uint64_t rattle_vk_present(void *ctx) { return ctx == &h; }
uint32_t rattle_vk_age(void *ctx) { assert(ctx == &h); return 0; }

static float scalar(uint32_t bits) {
    float value;
    memcpy(&value, &bits, sizeof value);
    return value;
}
uint64_t rattle_vk_submit(void *ctx, const uint32_t *p, uint32_t bytes) {
    static unsigned target;
    static unsigned retained_a, retained_b;
    assert(ctx == &h && bytes >= 28);
    for (p += 7, bytes -= 28; bytes; p += 3 + p[2]/4) {
        assert(bytes >= 12 && p[2] <= bytes-12);
        bytes -= 12 + p[2];
        if (*p == 12 && p[1] == 1) ++photos;
        if (*p == 5) {
            target = p[1];
            if (target == 1) ++frame.captured;
        }
        if (*p == 13) {
            ++frame.backdrops;
            assert(p[17] == 314 && p[18] == 64);
            assert(p[21] == 628 && p[22] - p[20] == 128);
        }
        if (*p == 3 && p[4] == 2) ++frame.copies;
        if (target) continue; // the outgoing capture is not the window
        if (*p == 11 && p[1] == 1) ++frame.reused;
        if (*p == 11 && p[1] == 0) {
            ++frame.retained_page;
            frame.alpha_a = retained_a;
            frame.alpha_b = retained_b;
        }
        if (*p == 2) frame.shift = scalar(p[7]);
        if (*p == 7) {
            assert(p[1] == h.width && p[3] == h.height + h.bottom && p[7] == (unsigned)h.left);
            if (!p[6]) assert(p[4] + p[5] == h.height);
            frame.clip = p[5];
        }
        if (*p == 8) ++frame.unclipped;
        if (*p != 9 && *p != 10) continue;
        assert(p[2] && !(p[2] % 40));
        bool retain = *p == 10 && p[1] == 0;
        if (retain) retained_a = retained_b = 0;
        for (unsigned i = 0; i < p[2]/40; ++i) {
            const uint32_t *q = p + 3 + 10*i;
            if ((q[6] >> 16) == 0xff44) frame.route = q[6] & 65535;
            if (q[6] == 0xffcc7700) { frame.top = scalar(q[1]); frame.height = scalar(q[3]); }
            if (q[6] == 0xff123456) frame.marker = scalar(q[0]);
            if (q[6] == 0xff993300) frame.tile = scalar(q[0]);
            if ((q[6] & 0xffffff) == 0x77aa00) {
                frame.alpha_a = q[6] >> 24;
                if (retain) retained_a = frame.alpha_a;
            }
            if ((q[6] & 0xffffff) == 0x77aa01) {
                frame.alpha_b = q[6] >> 24;
                if (retain) retained_b = frame.alpha_b;
                frame.shared_x = scalar(q[0]);
                frame.shared_y = scalar(q[1]);
            }
            if ((q[6] & 0xffffff) == 0x1255ab) {
                frame.x = scalar(q[0]) - 24;
                frame.alpha = q[6] >> 24;
                assert(scalar(q[1]) == 84 && scalar(q[2]) == 80 && scalar(q[3]) == 40);
            } else if (q[6] == 0xff4689ab) {
                frame.fill = scalar(q[2]);
            } else if (scalar(q[2]) == h.width && scalar(q[3]) == h.height && (q[6] >> 24) < 255) {
                frame.fade = q[6] >> 24;
            }
        }
    }
    return 1;
}

static uint64_t event(unsigned op, unsigned a, unsigned b) {
    return rattle_entry((uint8_t *)&h, op, a, b);
}
static void press(void) {
    assert(event(10, 50, 52) == 3);
    assert(event(12, 50, 52) == 3);
}
static void page(unsigned id) { assert(event(16, id, 0) == 3); }
static void tick_at(unsigned ms, bool running, unsigned line) {
    h.now += ms;
    frame = (struct sample){0};
    uint64_t result = event(6, 0, 0);
    if (result != (running ? 3 : 1)) {
        fprintf(stderr, "Frame at line %u: expected %s, got %llu\n", line, running ? "motion" : "idle",
                (unsigned long long)result);
        abort();
    }
}
#define tick(ms, running) tick_at(ms, running, __LINE__)
static void at(float x) {
    assert(frame.alpha && frame.x > x - 0.1f && frame.x < x + 0.1f);
}

static const uint32_t *snapshot(void) {
    const uint32_t *nodes = (void *)(uintptr_t)event(20, 1, 0);
    assert(nodes);
    return nodes;
}

static void scroll_by(unsigned distance) {
    assert(event(10, 150, 400) == 3 && event(11, 150, 400 - distance) == 3);
    assert(event(13, 0, 0) == 3);
    tick(0, false);
}

static void interaction(void) {
    h.animate = 1;
    page(26);
    tick(40, true); at(0);
    page(26); // stable keys retain a stagger's original deadline
    tick(70, true); at(45);
    press(); // interrupt without another 60ms wait
    tick(100, true); at(22.5f);
    tick(100, false); at(0);
    page(27);
    tick(0, false);
    assert(frame.top == 12 && frame.height == 180);
    scroll_by(72);
    assert(frame.top == -15 && frame.height == 135);
    h.animate = 0;
    tick(0, false);
    assert(frame.top == 0 && frame.height == 120); // no decorative parallax
    scroll_by(90);
    assert(frame.top == 0 && frame.height == 60);
    const uint32_t *nodes = snapshot();
    assert(nodes[7] == 2 && nodes[10] == 60 && nodes[12] == 110);
    assert(event(10, 100, 40) == 3 && event(12, 100, 40) == 3);
    assert(snapshot()[1] == 27); // the pinned title obscures the row
    assert(event(10, 100, 68) == 3 && event(12, 100, 68) == 3);
    assert(snapshot()[1] == 102);

    page(28);
    tick(0, false);
    assert(frame.marker == 568 && frame.tile == 314); // logical Row and themed virtual column
    nodes = snapshot();
    assert(nodes[7] == 201 && nodes[9] == 314 && nodes[11] == 604);
    assert(event(21, 201, 65540) == 3 && snapshot()[4] == 201);
    assert(event(21, 201, 65541) == 3 && !snapshot()[4]);
    assert(event(9, 122, 0) == 3 && event(9, 21, 0) == 3 && event(9, 66, 0) == 3);
    assert(snapshot()[1] == 102); // physical Left from the first RTL tile
    page(28);
    tick(0, false);
    assert(event(10, 40, 30) == 3 && event(12, 40, 30) == 3 && snapshot()[1] == 102);
    page(28);
    tick(0, false);
    assert(event(10, 542, 90) == 3 && event(12, 542, 90) == 3 && snapshot()[1] == 100);
    page(29);
    tick(0, false);
    assert(event(10, 38, 40) == 3 && event(12, 38, 40) == 3 && snapshot()[1] == 210);
    // The first sample navigates away before UP. The next tick and release
    // must not dispatch the old key against the replacement page.
    page(29); tick(0, false);
    assert(event(10, 38, 40) == 3);
    tick(0, false); tick(0, false);
    assert(event(12, 520, 40) == 1 && snapshot()[1] == 210);
    // A release at the settled value is quiet. A final coordinate arriving
    // only on UP must still be delivered, even without a MOVE.
    page(29); tick(0, false);
    assert(event(10, 314, 40) == 3);
    tick(0, false);
    assert(event(12, 314, 40) == 1 && snapshot()[1] == 29);
    assert(event(10, 314, 40) == 3);
    tick(0, false);
    assert(event(12, 38, 40) == 3 && snapshot()[1] == 210);
    page(29);
    tick(0, false);
    assert(event(9, 61, 0) == 3 && event(9, 22, 0) == 3 && snapshot()[1] == 204);

    page(30);
    tick(0, false);
    h.animate = 1;
    assert(event(10, 450, 50) == 3 && event(11, 136, 50) == 3);
    tick(0, false);
    assert(frame.alpha_a == 128 && frame.alpha_b == 128 && frame.shared_x == 124 && frame.shared_y == 61);
    assert(snapshot()[1] == 30); // no speculative navigation or replacement bindings
    assert(event(13, 0, 0) == 3);
    tick(1200, false);
    assert(frame.alpha_a == 255 && !frame.alpha_b && snapshot()[1] == 30);
    assert(event(10, 450, 50) == 3 && event(11, 136, 50) == 3 && event(12, 450, 50) == 3);
    tick(0, false); // the release location, not the last MOVE, wins
    assert(frame.alpha_a == 255 && !frame.alpha_b && snapshot()[1] == 30);
    assert(event(10, 450, 50) == 3 && event(11, 136, 50) == 3 && event(12, 136, 50) == 3);
    tick(0, true);
    assert(frame.shared_x == 124 && frame.shared_y == 61 && snapshot()[1] == 31);
    tick(1200, false);
    assert(frame.alpha_b == 255 && !frame.alpha_a);
    assert(event(10, 100, 50) == 3 && event(11, 414, 50) == 3);
    tick(0, false);
    assert(frame.alpha_b == 128 && frame.alpha_a == 128 && snapshot()[1] == 31);
    assert(event(12, 414, 50) == 3);
    tick(1200, false);
    assert(snapshot()[1] == 30);
    page(31); // a noninteractive transition also crossfades separate local keys
    tick(100, true);
    assert(frame.shared_x == 124 && frame.shared_y == 61 && frame.alpha_a == 128 && frame.alpha_b == 128);
    tick(100, false);

    page(32);
    tick(0, false);
    assert(event(10, 250, 40) == 3 && event(12, 160, 40) == 3 && snapshot()[1] == 32);
    assert(event(10, 250, 40) == 3 && event(12, 154, 40) == 3 && snapshot()[1] == 105);
    page(32);
    scroll_by(20);
    assert(event(10, 150, 90) == 3 && event(11, 150, 180) == 3 && event(12, 150, 180) == 3);
    assert(snapshot()[1] == 32); // scrolled at touch-down: scroll, don't refresh
    assert(event(10, 150, 90) == 3 && event(11, 150, 180) == 3 && event(12, 150, 130) == 3);
    assert(snapshot()[1] == 32); // retreated below threshold before release
    assert(event(10, 150, 90) == 3 && event(12, 150, 162) == 3 && snapshot()[1] == 106);
    page(32);
    assert(event(10, 150, 165) == 3);
    h.now += 360;
    assert(event(11, 150, 305) == 3 && event(13, 0, 0) == 3 && snapshot()[1] == 32);
    assert(event(10, 150, 165) == 3);
    h.now += 360;
    assert(event(12, 150, 630) == 3 && snapshot()[1] == 1342);
    page(32);
    assert(event(10, 150, 165) == 3);
    h.now += 360;
    assert(event(12, 150, 120) == 3 && snapshot()[1] == 2134);

    page(33);
    nodes = snapshot();
    assert(nodes[15] == 13 && !memcmp(nodes + 16, "Amount, 12.50", 13));
    assert(event(21, 8, 65536) == 3 && !event(18, 0, 0));
    assert(event(15, editor_token, UINT32_MAX) == 1 && event(18, 0, 0));
    assert(event(21, 8, 65536) == 3);
    assert(event(15, editor_token, 0) == 3 && snapshot()[1] == 108); // empty Save is not Cancel
    page(34);
    tick(0, false);
    assert(frame.height == 43);
    h.font = 200;
    assert(event(2, 0, 0) == 3);
    tick(0, false);
    assert(frame.height == 56); // 21sp at 2x instead of 32sp at 1x
    assert(event(10, 50, 80) == 3 && event(12, 50, 80) == 3 && snapshot()[1] == 101);
    h.font = 100;
    h.rtl = 1;
    assert(event(2, 0, 0) == 3);
    page(19); // platform direction, no explicit layout_rtl
    tick(0, false);
    assert(event(10, 480, 40) == 3 && event(12, 480, 40) == 3 && snapshot()[1] == 100);
    h.animate = 0;
    page(30);
    assert(event(10, 100, 50) == 3 && event(11, 410, 50) == 3);
    tick(0, false);
    assert(frame.alpha_a == 255 && !frame.alpha_b && !frame.shift);
    assert(event(12, 410, 50) == 3 && snapshot()[1] == 31);
    assert(event(10, 410, 50) == 3 && event(12, 100, 50) == 3 && snapshot()[1] == 30);
    h.animate = 1;
    page(17);
    tick(0, false); at(500);
    assert(event(10, 540, 100) == 3);
    h.now += 20;
    assert(event(11, 600, 100) == 3);
    tick(0, false); at(560); // mirrored placement, physical finger travel
    assert(event(12, 600, 100) == 3);
    tick(1, true); assert(frame.x > 560);
    tick(1200, false); at(500);
}

static unsigned coast(unsigned slow, unsigned fast) {
    page(22);
    assert(event(9, 122, 0) == 3); // Home, independent of route scroll restoration
    tick(0, false);
    assert(!snapshot()[5]);
    assert(event(10, 120, 550) == 3);
    h.now += 20;
    assert(event(11, 120, 430) == 3);
    assert(event(12, 120, 430) == 3);
    unsigned i = 0;
    do {
        assert(++i < 160);
        h.now += i % 2 ? slow : fast;
        uint64_t status = event(6, 0, 0);
        if (status == 1) break;
        assert(status == 3);
    } while (true);
    return snapshot()[5];
}

static void scheduling(void) {
    h.rtl = 0;
    h.now = UINT32_MAX - 64;
    unsigned a = coast(17, 16), b = coast(8, 9), c = coast(17, 8);
    printf("Fling 60/120/switch (px): %u/%u/%u\n", a, b, c);
    // 120px drag; gesture filter yields 3000px/s. Decelerate to 80px/s.
    assert(a == 120 + (3000 - 80) / 5 && a == b && a == c);
    page(35);
    tick(0, false);
    printf("Identical text, four widths: %u rasterizations\n", masks);
    assert(masks == 2); // one uncut line, one ellipsized
    tick(12, false);
    assert(masks == 2);
    h.font = 125;
    tick(10, false);
    assert(masks == 4); // font scale alone retires masks and retained commands
    assert(event(16, 99, 0) == 1); // quiet completion
    assert(event(10, 100, 220) == 3 && event(11, 100, 222) == 1);
    assert(event(11, 100, 180) == 1); // already at limit, no pressed row
    assert(event(13, 0, 0) == 3);
    page(36);
    tick(0, false); // an unfinished decode must not schedule another vsync
    assert(!photos);
    ready = true;
    tick(35, false); // the worker notification supplies this frame
    assert(photos == 1);
}

static void components(void) {
    h.animate = 1;
    h.font = 100;
    page(37); tick(0, false);
    page(38); tick(100, true);
    assert(frame.top == 62 && frame.height == 110);
    assert(snapshot()[10] == 52); // B is first in layout but still moving from 92 to 12
    assert(event(10, 100, 150) == 3 && event(12, 100, 150) == 3);
    assert(snapshot()[1] == 101); // overlapping rows: last painted wins
    page(37); tick(0, false);
    page(38); tick(50, true);
    float interrupted = frame.top;
    page(37); tick(0, true);
    assert(frame.top == interrupted);
    h.animate = 0;
    tick(0, false);
    assert(frame.top == 12 && frame.height == 80);
    page(39); tick(0, false);
    assert(event(10, 490, 227) == 3 && event(12, 490, 227) == 3);
    tick(0, false); assert(frame.route == 103);
    page(39); tick(0, false);
    assert(event(9, 123, 0) == 3 && event(9, 66, 0) == 3);
    tick(0, false); assert(frame.route == 50100);
    page(40); tick(0, false);
    assert(snapshot()[3] == 4);
    assert(event(10, 150, 620) && event(12, 150, 477));
    tick(0, false);
    const uint32_t *nodes = snapshot();
    assert(nodes[3] == 4 && nodes[10] == 720 - 260 + 48);
    assert(event(21, 0, 65539) == 3 && snapshot()[3] != 4);
    h.animate = 1;
    page(42); tick(100, true); assert(snapshot()[1] == 42 && progress == 5000);
    tick(100, false); assert(progress == 10000);
    page(43); tick(60, true); tick(1200, false); // placeholders must go idle
    page(38); tick(0, false); // the first mount has no previous positions
    for (unsigned i = 0; i < 8; ++i) { page(37 + (i & 1)); tick(100, true); tick(100, false); }
    const unsigned warm = allocations;
    const clock_t start = clock();
    for (unsigned i = 0; i < 500; ++i) { page(37 + (i & 1)); tick(100, true); tick(100, false); }
    const double us = (clock() - start) * 1e6 / CLOCKS_PER_SEC / 500;
    printf("View: 500 two-action reorders + 1000 frames, %u Rattle allocations, %.2f us CPU/reorder under QEMU\n",
           allocations - warm, us);
    assert(allocations == warm);
}

int main(void) {
    h.model = calloc(1, 81920);
    h.engine = malloc(rattle_entry(NULL, 0, 0, 0));
    assert(event(1, 0, 0) == 1 && event(4, 0, 0) == 1 && event(2, 0, 0) == 3);
    assert(event(6, 0, 0) == 1);
    at(0);
    press();
    tick(-5, true); at(0); // vsync predates input
    tick(55, true); at(68.06f); // 50 ms across clock wrap, k=400, c=20
    assert(frame.reused == 1);
    page(1); // same target via a full render does not restart the spring
    tick(10, true); at(89.74f);
    press();
    tick(0, true); at(89.74f);
    tick(1, true); assert(frame.x > 91); // still moving forward after reversal
    tick(1200, false); at(0);
    press();
    tick(180, true); at(232.59f); assert(frame.alpha == 255);
    tick(1000, false); at(200);
    press();
    tick(60, true); at(110.26f);
    h.animate = 0;
    tick(0, false); at(0);
    h.animate = 1;
    tick(1, false); at(0);

    page(2);
    tick(100, true); assert(frame.captured == 1 && frame.shift == 314);
    tick(100, false); assert(!frame.shift);
    press();
    tick(20, true); at(0);
    tick(120, true); at(100);
    page(2);
    tick(50, true); at(150);
    tick(50, false); at(200);
    page(3);
    tick(100, true); assert(frame.shift == -314);
    press(); // input interrupts a transition, but not panel interpolation
    tick(100, true); at(150); assert(!frame.shift);
    tick(100, false); at(0);
    page(4);
    tick(100, true); assert(frame.clip == 360 && frame.unclipped == 1);
    tick(100, false); assert(!frame.clip);
    press();
    tick(100, true); at(150);
    tick(100, false); at(200);
    page(5);
    tick(50, true); assert(frame.fade == 127 && !frame.alpha);
    tick(100, true); assert(frame.fade == 127); at(200);
    tick(50, false); assert(!frame.fade);
    page(6);
    tick(0, false); assert(!frame.captured);
    press();
    tick(0, false); at(0);
    page(7);
    tick(10, true); assert(frame.shift > 0 && frame.shift < h.width);
    h.animate = 0;
    tick(10, false); assert(!frame.shift);
    page(2);
    tick(0, false); assert(!frame.captured && !frame.shift);
    h.animate = 1;
    page(8);
    tick(100, true); assert(frame.shift > 254 && frame.shift < 256); // critical damping
    page(9);
    tick(0, false); assert(!frame.captured && !frame.shift);
    press();
    tick(20, true); assert(frame.x > 200);
    tick(3980, false); at(200); // bounded even at the parameter limits
    page(10);
    press();
    tick(0, false); at(0);
    page(11);
    press();
    tick(50, true); at(31.25f);
    tick(150, false); at(200);
    page(12);
    press(); // unmount the track without removing the reserved row
    tick(0, false); assert(!frame.alpha);
    press();
    tick(0, false); at(200);
    press();
    page(13);
    tick(0, false); assert(!frame.alpha);
    press();
    tick(50, true); assert(!frame.alpha); // still offscreen, but entering
    tick(130, true); at(362.97f);
    tick(1200, false); at(200);
    page(14); // legacy meters share the same keyed track table implementation
    tick(0, false); assert(frame.fill == 580);
    press();
    tick(100, true); assert(frame.fill == 290);
    tick(100, false); assert(frame.fill == 0);
    page(15);
    tick(0, false); at(0);
    page(16);
    tick(100, true); at(100); assert(frame.captured && frame.shift == 0);
    tick(100, false); at(200);
    page(15);
    tick(0, false); at(0);
    page(16);
    tick(50, true); at(50);
    h.animate = 0;
    tick(0, false); at(200);
    h.animate = 1;
    page(17);
    tick(0, false); at(0);
    assert(event(10, 60, 100) == 3);
    h.now += 20;
    assert(event(11, 120, 100) == 3);
    tick(0, false); at(60);
    assert(event(12, 120, 100) == 3);
    tick(1, true); assert(frame.x > 60); // release velocity carries past the finger
    tick(1200, false); at(0);
    page(18);
    tick(0, true); assert(frame.backdrops == 1 && frame.copies == 1);
    tick(40, true); assert(!frame.backdrops && frame.copies == 1);
    tick(1200, false); assert(!frame.backdrops && frame.copies == 1);
    assert(event(10, 100, 650) == 1);
    assert(event(12, 100, 650) == 3);
    tick(50, true); assert(!frame.backdrops && frame.copies == 1);
    tick(1200, false); assert(!frame.backdrops && frame.copies == 1);
    page(19);
    tick(0, false);
    assert(event(10, 460, 310) == 3 && event(11, 460, 292) == 3);
    tick(8, false); assert(frame.retained_page); // short scroll reuses the grid
    assert(event(13, 0, 0) == 3);
    assert(event(10, 460, 90) == 3 && event(12, 460, 90) == 3);
    tick(0, false); assert(frame.route == 103); // second cell of second row
    page(19);
    tick(0, false);
    assert(event(9, 122, 0) == 3 && event(9, 22, 0) == 3);
    assert(event(9, 19, 0) == 3); // no line above; retain the second column
    assert(event(9, 20, 0) == 3 && event(9, 61, 256) == 3);
    assert(event(9, 66, 0) == 3);
    tick(0, false); assert(frame.route == 102); // down a row, then Shift+Tab
    page(19);
    tick(0, false);
    assert(event(9, 123, 0) == 3 && event(9, 20, 0) == 3);
    assert(event(9, 22, 0) == 3 && event(9, 160, 0) == 3);
    tick(0, false); assert(frame.route == 150); // partial final row, no wrap to overscan
    page(19);
    tick(0, false);
    assert(event(9, 122, 0) == 3 && event(9, 19, 0) == 3);
    for (unsigned k = 0; k < 22; ++k) assert(event(9, 20, 0) == 3);
    assert(event(9, 66, 0) == 3);
    tick(0, false); assert(frame.route == 144); // repeats across multiple windows without a frame
    page(19);
    tick(0, false);
    assert(event(9, 123, 0) == 3);
    for (unsigned k = 0; k < 22; ++k) assert(event(9, 19, 0) == 3);
    assert(event(9, 66, 0) == 3);
    tick(0, false); assert(frame.route == 106);
    page(20);
    tick(0, false);
    assert(event(10, 350, 90) == 3 && event(11, 320, 90) == 3);
    tick(8, false); assert(frame.shift == -30);
    assert(event(12, 320, 90) == 3);
    tick(20, true); assert(frame.shift < 0 && frame.shift > -30);
    tick(1200, false); assert(frame.shift == 0);
    assert(event(10, 350, 90) == 3 && event(11, 150, 90) == 3 && event(12, 150, 90) == 3);
    tick(0, true); assert(frame.shift == 428 && frame.route == 21);
    tick(1200, false); assert(frame.shift == 0);
    h.animate = 0;
    assert(event(9, 21, 0) == 3);
    tick(0, false); assert(frame.route == 20 && frame.shift == 0);
    for (unsigned y = 227; y <= 228; ++y) {
        page(22);
        tick(0, false);
        assert(event(10, 120, y) == 3 && event(12, 120, y) == 3);
        tick(0, false); assert(frame.route == 101 + y - 227);
    }
    page(22);
    tick(0, false);
    const uint32_t *list = (void *)(uintptr_t)event(20, 1, 0);
    assert(list && list[5] == 0 && list[6] > 3000000 && list[7] == 0x01000000);
    assert(event(21, 0, 65538) == 3);
    assert(event(21, 0x01000000, 65536) == 1); // retired generation
    tick(0, false);
    list = (void *)(uintptr_t)event(20, 0, 0);
    assert(list && list[5] == h.height && list[7] > 0x01000000);
    assert(event(9, 123, 0) == 3 && event(9, 66, 0) == 3);
    tick(0, false); assert(frame.route == 50099);
    page(24);
    tick(0, false);
    assert(event(10, 120, 60) == 3);
    h.now += 100;
    assert(event(11, 200, 60) == 3 && event(12, 200, 60) == 3);
    tick(0, false); assert(!frame.route);
    assert(event(10, 120, 60) == 3);
    h.now += 350;
    assert(event(11, 200, 60) == 3 && event(12, 200, 60) == 3);
    tick(0, false); assert(frame.route == 105);
    page(25);
    tick(0, false);
    assert(event(10, 100, 60) == 3);
    h.change = 1; h.other = 7; h.other_x = 200; h.other_y = 60;
    assert(event(11, 100, 60) == 3);
    h.change = 0; h.other_x = 280;
    assert(event(11, 80, 60) == 3);
    tick(0, false); assert(frame.route == 180); // span doubles, centroid moves from 150 to 180
    h.other = -1;
    page(23);
    tick(0, false);
    const uint32_t *nodes = (void *)(uintptr_t)event(20, 1, 0);
    assert(nodes && nodes[1] == 23 && nodes[7] == 7 && nodes[8] == 49 && nodes[15] == 26);
    assert(!memcmp(nodes + 16, "Note, ab𐐀مرحبا\nend", 26));
    assert(event(21, 7, 65536) == 3 && editor_token);
    assert(event(15, editor_token, UINT32_MAX) == 1);
    interaction();
    scheduling();
    components();
    assert(event(8, 0, 0) == 1);
    free(h.engine);
    free(h.model);
    puts("Passed: keyed motion, stagger, springs, reduced motion, interactive routes, header, RTL, gestures, editor and focus");
}
