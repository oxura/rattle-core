// SPDX-License-Identifier: Apache-2.0
// Run inside a real Android application process: the NDK font matcher
// depends on the system font collection initialized by the framework.
// No JNI layout or GPU is involved in the assertions.
#include "activity.h"
#include <android/native_activity.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(test) do { if (!(test)) __android_log_assert(#test, TEST_TAG, "failed at line %d: %s", __LINE__, #test); } while (0)

static uint64_t render(struct host *h, const char *label, int px) {
    uint64_t m = text_mask(h, (const uint8_t *)label, strlen(label), 2, px, 1200);
    CHECK(m >> 32 && h->stride == (int)(m & 65535) + 2 && h->rows == (int)((m >> 16) & 65535) + 2);
    unsigned ink = 0;
    for (int y = 0; y < h->rows; ++y) {
        for (int x = 0; x < h->stride; ++x) {
            if (!h->pixels[y*h->stride+x]) continue;
            CHECK(x && x+1 < h->stride && y && y+1 < h->rows);
            ++ink;
        }
    }
    CHECK(ink > 20);
    return m;
}

JNIEXPORT void ANativeActivity_onCreate(ANativeActivity *activity, void *state, size_t n) {
    (void)state;
    (void)n;
    struct android_app app = {.config = AConfiguration_new()};
    AConfiguration_setLanguage(app.config, "en");
    struct host h = {.app = &app};
    uint64_t first = render(&h, "Café", 36);
    size_t size = h.rows * h.stride;
    uint8_t *copy = malloc(size);
    CHECK(copy);
    memcpy(copy, h.pixels, size);
    CHECK(render(&h, "Cafe\xcc\x81", 36) == first && !memcmp(copy, h.pixels, size));
    CHECK((render(&h, "office", 48) >> 32) > (render(&h, "office", 24) >> 32));
    render(&h, "Заказ 42", 42);
    render(&h, "مرحبا بالعالم 123", 44);
    render(&h, "Hindi: नमस्ते", 40);
    // The API 30 image uses an OpenType collection for CJK, not Roboto.
    render(&h, "東京 42", 40);
    render(&h, "שָׁלוֹם 123 / abc", 35);
    // The same visual order with an explicit base direction and with the
    // first strong RTL character selecting the paragraph direction.
    CHECK(!(render(&h, "Field 24", 36) >> 63));
    uint64_t rtl = render(&h, "مرحبا 42", 36);
    CHECK(rtl >> 63);
    size_t bytes = h.rows * h.stride;
    uint8_t *visual = malloc(bytes);
    CHECK(visual);
    memcpy(visual, h.pixels, bytes);
    CHECK(render(&h, "\xe2\x80\x8fمرحبا 42", 36) == rtl && !memcmp(visual, h.pixels, bytes));
    free(visual);
    CHECK(!text_mask(&h, (const uint8_t *)"ellipsis", 8, 2, 36, 7));
    CHECK(!text_mask(&h, (const uint8_t *)"a\nb", 3, 2, 36, 200));
    // Switch away from the original size, reuse it, then force eviction.
    CHECK(render(&h, "Café", 36) == first && !memcmp(copy, h.pixels, size));
    for (int i = 8; i <= 128; ++i) render(&h, "0123456789", i);
    CHECK(render(&h, "Café", 36) == first && !memcmp(copy, h.pixels, size));
    release_text(&h);
    CHECK(render(&h, "Café", 36) == first && !memcmp(copy, h.pixels, size));
    release_text(&h);
    free(copy);
    AConfiguration_delete(app.config);
    __android_log_print(ANDROID_LOG_INFO, TEST_TAG, "Passed: native shaping, bidi, combining marks, fallback boundary, glyph eviction and recreation");
    ANativeActivity_finish(activity);
}
