// SPDX-License-Identifier: Apache-2.0
// ports/android/apk.py --native --probe ports/android/tests/gestures.c ports/android/bench/gestures.rt
#include "probe.h"

enum { DOWN = 10, MOVE, UP, CAPTURE = 19, DRAG, RELEASE, CANCEL, GLIDE };
#define PAGE UINT64_C(0xffffffff00000000)
#define QUIET (UINT64_C(1) << 57)
#define PATCH (UINT64_C(1) << 60)
#define INERTIA (UINT64_C(1) << 62)
#define CANCELLED (UINT64_C(1) << 63)

// Remember the newest binding from each full or partial scene, just as
// NativeActivity does. A retained row's old token must no longer work.
static uint32_t sun, sky, reset, slider;
static const uint8_t *control(int kind, unsigned key) {
    for (unsigned i = 0; i + 11 <= frame && session[i]; ) {
        if (session[i] == kind && word(session+i+1) == key) return session+i;
        i += 11 + session[i+9] + 256 * session[i+10];
    }
    return NULL;
}

static uint64_t scene(int op, unsigned target, unsigned value) {
    uint64_t r = send_event(op, target, value);
    const uint8_t *row;
    if ((row = control(33, 1))) sun = word(row+5);
    if ((row = control(33, 2))) sky = word(row+5);
    if ((row = control(33, 6))) reset = word(row+5);
    if ((row = control(42, 3))) slider = word(row+5);
    return r;
}

static int position(int x, int y, unsigned size) {
    const uint8_t *a = control(42, 3), *b = control(42, 4), *c = control(42, 5);
    return a && b && c && word(a+11) == (unsigned)(x+72) && word(b+11) == (unsigned)(y+48)
        && word(c+11) == size-32;
}

static int saved(unsigned palette, int x, int y, unsigned size) {
    return send_event(SAVE, 0, 0) == 20 && word(session+4) == palette
        && word(session+8) == (unsigned)(x+72) && word(session+12) == (unsigned)(y+48)
        && word(session+16) == size;
}

static void sample(int id, int x, int y, int other, int x2, int y2, int change, uint32_t ms) {
    int32_t p[] = {x, y, id, x2, y2, other, change, (int32_t)ms};
    memcpy(session, p, sizeof p);
}

static void point(int id, int x, int y, uint32_t ms) { sample(id, x, y, -1, 0, 0, 0, ms); }
static uint64_t begin(unsigned token, uint32_t ms) {
    point(7, 200, 200, ms);
    return send_event(CAPTURE, token, 320);
}

static int exercise(void) {
    CHECK(scene(OPEN, 320 | 100 << 16, 0) && sun && sky && reset && slider);
    CHECK(!begin(reset, 0) && !begin(slider, 0));
    // Exactly 8dp still taps. Perpendicular motion escapes the horizontal
    // action and scrolls the original page from the original DOWN position.
    CHECK(begin(sun, 1) && !send_event(DOWN, 1, 16));
    point(7, 216, 200, 20);
    CHECK(scene(DRAG, sun, 1) == QUIET);
    CHECK(scene(RELEASE, sun, 1) == PAGE && send_event(UP, 20, 16) >> 32 == 3);
    CHECK(begin(sky, 30) && !send_event(DOWN, 30, 16));
    point(7, 198, 140, 46);
    CHECK(scene(DRAG, sky, 1) == PAGE && send_event(MOVE, 46, 16) == (UINT64_C(1) << 32 | 60));

    // Both swipe directions on one action; a short drag is not a swipe.
    CHECK(begin(sky, 100));
    point(7, 74, 200, 150);
    CHECK(scene(RELEASE, sky, 1) == QUIET && saved(0, 0, 0, 72));
    unsigned prior = sky;
    CHECK(begin(sky, 160));
    point(7, 72, 200, 200);
    CHECK(scene(RELEASE, sky, 1) & PATCH);
    CHECK(sky != prior && !begin(prior, 220) && saved(1, 0, 0, 72));
    CHECK(begin(sky, 230));
    point(7, 360, 200, 262);
    CHECK(scene(RELEASE, sky, 1) & PATCH);
    CHECK(saved(0, 0, 0, 72));

    // Drag is a preview. Cancellation restores it and consumes all late UPs.
    CHECK(begin(sun, 300));
    prior = sun;
    point(7, 140, 180, 320);
    CHECK((scene(DRAG, sun, 1) & PATCH) && position(-30, -10, 72));
    CHECK(!scene(RELEASE, prior, 1) && saved(0, 0, 0, 72));
    CHECK((scene(CANCEL, sun, 0) & CANCELLED) && position(0, 0, 72));
    CHECK(!scene(RELEASE, sun, 1));
    CHECK(begin(sun, 330));
    point(7, 250, 140, 340);
    CHECK(scene(DRAG, sun, 1) & PATCH);
    point(9, 250, 140, 350);
    CHECK((scene(DRAG, sun, 1) & CANCELLED) && position(0, 0, 72));

    // IDs swap array positions. Pan the midpoint 20dp right and 15dp down,
    // zoom 1.5x, lift the original finger, then continue with the survivor.
    CHECK(begin(sun, 400));
    sample(7, 200, 200, 15, 400, 200, 1, 405);
    CHECK(scene(DRAG, sun, 1) == QUIET);
    sample(15, 490, 230, 7, 190, 230, 0, 430);
    CHECK((scene(DRAG, sun, 1) & PATCH) && position(20, 15, 108));
    sample(15, 490, 230, 7, 190, 230, 2, 450);
    CHECK((scene(DRAG, sun, 1) & PATCH) && position(20, 15, 108));
    point(15, 466, 210, 470);
    CHECK((scene(DRAG, sun, 1) & PATCH) && position(8, 5, 108));
    // Another pinch in the same gesture is relative to the last scale.
    sample(15, 466, 210, 3, 666, 210, 1, 480);
    CHECK(scene(DRAG, sun, 1) == QUIET);
    sample(15, 536, 170, 3, 596, 250, 2, 500);
    CHECK((scene(DRAG, sun, 1) & PATCH) && position(8, 5, 54));
    point(15, 536, 170, 510);
    CHECK((scene(RELEASE, sun, 1) & INERTIA) == 0 && saved(0, 8, 5, 54));

    // An unintentional two-finger tap cannot press the action beneath it.
    CHECK(begin(sun, 530));
    sample(7, 200, 200, 2, 280, 200, 1, 540);
    CHECK(scene(DRAG, sun, 1) == QUIET);
    sample(7, 200, 200, 2, 280, 200, 2, 550);
    CHECK(scene(DRAG, sun, 1) == QUIET);
    point(7, 200, 200, 560);
    CHECK(scene(RELEASE, sun, 1) == (CANCELLED | QUIET));
    CHECK(saved(0, 8, 5, 54));

    // Release velocity survives clock wrap. An older vsync cannot step
    // backwards. A new DOWN first cancels the glide, retaining its progress.
    CHECK(scene(PRESS, reset, 0));
    CHECK(begin(sun, UINT32_MAX-14));
    point(7, 240, 200, 5);
    CHECK(scene(RELEASE, sun, 1) & INERTIA);
    CHECK((scene(GLIDE, sun, 3) & INERTIA) && position(20, 0, 72));
    CHECK((scene(GLIDE, sun, 21) & INERTIA) && position(27, 0, 72));
    CHECK(scene(CANCEL, sun, 0) == (CANCELLED | QUIET) && !scene(GLIDE, sun, 37));
    CHECK(saved(0, 27, 0, 72));
    // Reduced motion and a stationary hold both suppress momentum.
    CHECK(begin(sun, 100));
    point(7, 160, 200, 120);
    CHECK(!(scene(RELEASE, sun, 0) & INERTIA) && saved(0, 7, 0, 72));
    CHECK(begin(sun, 140));
    point(7, 160, 200, 160);
    CHECK(scene(DRAG, sun, 1) & PATCH);
    point(7, 160, 200, 300);
    CHECK(!(scene(RELEASE, sun, 1) & INERTIA) && saved(0, -13, 0, 72));
    // A fling must come to rest without an outside cancellation.
    CHECK(begin(sun, 400));
    point(7, 200, 224, 450);
    CHECK(scene(RELEASE, sun, 1) & INERTIA);
    uint64_t r = INERTIA;
    for (unsigned ms = 466; ms < 1600 && (r & INERTIA); ms += 16) r = scene(GLIDE, sun, ms);
    CHECK((r & PATCH) && !(r & INERTIA) && !scene(GLIDE, sun, 1700));
    CHECK(send_event(SAVE, 0, 0) == 20 && word(session+12) > 48+12 && word(session+12) < 48+48);
    return 0;
}
