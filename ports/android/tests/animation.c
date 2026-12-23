// SPDX-License-Identifier: Apache-2.0
// Observe packed scene instances and compositor commands at the Vulkan FFI.
#include <assert.h>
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
bool rattle_edit(struct host *, uint32_t, const uint8_t *, uint32_t, const uint8_t *, uint32_t,
                 uint32_t, uint32_t, const int32_t *) { abort(); }
void *rattle_images(struct host *) { abort(); }
void rattle_images_close(void *) { abort(); }
void rattle_images_presented(void *) { abort(); }
uint64_t rattle_photo(void *, uint64_t, const uint8_t *, unsigned) { abort(); }
uint64_t rattle_mask(struct host *, const uint8_t *, unsigned, unsigned, int) { abort(); }
int rattle_upload(struct host *, uint64_t, int, int) { abort(); }

void *rattle_vk_prepare(void) { return &h; }
int32_t rattle_vk_open(void *ctx, struct host *host) { return ctx == host && host == &h; }
int32_t rattle_vk_detach(void *ctx) { return ctx == &h; }
void rattle_vk_close(void *ctx) { assert(ctx == &h); }
uint64_t rattle_vk_present(void *ctx) { return ctx == &h; }

static float scalar(uint32_t bits) {
    float value;
    memcpy(&value, &bits, sizeof value);
    return value;
}
uint64_t rattle_vk_submit(void *ctx, const uint32_t *p, uint32_t bytes) {
    static unsigned target;
    assert(ctx == &h && bytes >= 28);
    for (p += 7, bytes -= 28; bytes; p += 3 + p[2]/4) {
        assert(bytes >= 12 && p[2] <= bytes-12);
        bytes -= 12 + p[2];
        if (*p == 5) {
            target = p[1];
            if (target == 1) ++frame.captured;
        }
        if (*p == 13) ++frame.backdrops;
        if (*p == 3 && p[4] == 2) ++frame.copies;
        if (target) continue; // the outgoing capture is not the window
        if (*p == 11 && p[1] == 1) ++frame.reused;
        if (*p == 11 && p[1] == 0) ++frame.retained_page;
        if (*p == 2) frame.shift = scalar(p[7]);
        if (*p == 7) {
            assert(p[1] == h.width && p[3] == h.height + h.bottom && p[7] == (unsigned)h.left);
            if (!p[6]) assert(p[4] + p[5] == h.height);
            frame.clip = p[5];
        }
        if (*p == 8) ++frame.unclipped;
        if (*p != 9 && *p != 10) continue;
        assert(p[2] && !(p[2] % 40));
        for (unsigned i = 0; i < p[2]/40; ++i) {
            const uint32_t *q = p + 3 + 10*i;
            if ((q[6] >> 16) == 0xff44) frame.route = q[6] & 65535;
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
static void tick(unsigned ms, bool running) {
    h.now += ms;
    frame = (struct sample){0};
    assert(event(6, 0, 0) == (running ? 3 : 1));
}
static void at(float x) {
    assert(frame.alpha && frame.x > x - 0.1f && frame.x < x + 0.1f);
}

int main(void) {
    h.model = calloc(1, 81920);
    h.engine = malloc(rattle_entry(NULL, 0, 0, 0));
    assert(event(1, 0, 0) == 1 && event(4, 0, 0) == 1 && event(2, 0, 0) == 1);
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
    assert(event(8, 0, 0) == 1);
    free(h.engine);
    free(h.model);
    puts("Passed: keyed motion, spring response and velocity, reduced motion, clock wrap, page composition and idle");
}
