// SPDX-License-Identifier: Apache-2.0
// Replay production Rattle frames and image-cache requests at the platform
// boundaries. No JNI decoder or graphics driver is involved in these counts.
#include <assert.h>
#include <stdio.h>
#include <time.h>
#include "../images.c"

static struct images cache = {.frame = 1, .lock = PTHREAD_MUTEX_INITIALIZER, .work = PTHREAD_COND_INITIALIZER};
static unsigned textures[PHOTO_SLOTS], photo_bytes;
struct images *__wrap_rattle_images(struct host *h) { assert(h->engine); return &cache; }
void __wrap_rattle_images_close(struct images *c) { assert(c == &cache); }

int32_t rattle_vk_photo(void *ctx, unsigned slot, unsigned w, unsigned h, const void *pixels) {
    assert(ctx == &cache && slot < PHOTO_SLOTS);
    textures[slot] = *(const uint8_t *)pixels;
    photo_bytes += w * h * 4;
    return 1;
}

// Move a full viewport by one tile. Finish each decode between frames;
// slot eviction, pinning, cache hits and pixel uploads run in images.c.
static unsigned tiles(unsigned first) {
    unsigned cold = 0;
    for (unsigned i = 0; i < PHOTO_SLOTS; i++) {
        uint8_t id = first + i;
        uint64_t t = rattle_photo(&cache, (uintptr_t)&cache, &id, 1);
        assert(rattle_photo(&cache, (uintptr_t)&cache, &id, 1) == t);
        if (!t) ++cold;
        else assert(t <= PHOTO_SLOTS && textures[t-1] == id);
    }
    uint8_t overflow = first + PHOTO_SLOTS;
    assert(rattle_photo(&cache, (uintptr_t)&cache, &overflow, 1) == UINT64_MAX);
    rattle_images_presented(&cache);
    for (unsigned i = 0; i < PHOTO_SLOTS; i++) {
        struct photo *p = &cache.photos[i];
        if (p->state != QUEUED) continue;
        p->state = READY;
        p->width = p->height = 128;
        p->rgba = calloc(128 * 128, 4);
        *(uint8_t *)p->rgba = p->path[7];
    }
    return cold;
}

static uint8_t wire[65536];
static unsigned length;
static void record(uint8_t kind, uint32_t x, uint32_t size, const void *payload, uint16_t n) {
    assert(length + 11 + n <= sizeof wire);
    uint8_t *p = wire + length;
    *p = kind;
    memcpy(p + 1, &x, 4);
    memcpy(p + 5, &size, 4);
    memcpy(p + 9, &n, 2);
    if (n) memcpy(p + 11, payload, n);
    length += 11 + n;
}

// Positive = photo ID, negative = label ID, zero = shape, -1000 = shadow.
static int order[1024];
static unsigned total, drawn, batches, stream_bytes, mask_bytes, label, uv[600];
static void panel(void) {
    length = 0;
    total = 1; // stationary page background
    record(35, 0, 1, NULL, 0);
    record(23, 1, 0, NULL, 0);
    record(25, 580, 640, NULL, 0);
}
static void photo(unsigned id) {
    uint8_t payload[] = {4,0,0,0, 1,0,0,0, id};
    record(50, 0, 16 << 16 | 16, payload, sizeof payload);
    order[total++] = id;
}
static void text(unsigned id) {
    char buf[32];
    int n = snprintf(buf, sizeof buf, "tile:%03u", id);
    record(26, 0, 16 << 16 | 50, buf, n);
    order[total++] = -(int)id;
}

uint64_t rattle_model(uint8_t *data, uint64_t op, uint32_t a, uint32_t b) {
    if (op == 6) return 2;
    if (op == 5) return 0;
    assert(op == 0 && a && !b);
    memcpy(data, wire, length);
    return length;
}
void *rattle_assets(struct host *h) { return h->app; }
int64_t rattle_snapshot(struct host *h, int mode, unsigned size, unsigned scroll) {
    assert(h->model && !mode && !size && !scroll);
    return 0;
}
bool rattle_edit(struct host *, uint32_t, const uint8_t *, uint32_t, const uint8_t *, uint32_t,
                 uint32_t, uint32_t, const int32_t *) { abort(); }
unsigned rattle_schedule(struct host *h, unsigned id, unsigned n) { assert(h->engine && !id && !n); return 1; }
uint64_t rattle_mask(struct host *h, const uint8_t *s, uint32_t n, uint32_t style, int width) {
    assert(h->engine && !style && width == 50 && n == 8 && !memcmp(s, "tile:", 5));
    label = (s[5]-'0') * 100 + (s[6]-'0') * 10 + s[7]-'0';
    return 8 << 16 | 22;
}
int rattle_upload(struct host *h, uint64_t texture, int x, int y) {
    assert(h->engine && texture == (uintptr_t)&cache && label < 600);
    uv[label] = (y+1) << 16 | (x+1);
    mask_bytes += 24 * 10;
    return 1;
}

void *rattle_vk_prepare(void) { return &cache; }
int32_t rattle_vk_open(void *ctx, struct host *h) { return ctx == &cache && h->engine; }
int32_t rattle_vk_detach(void *ctx) { return ctx == &cache; }
void rattle_vk_close(void *ctx) { assert(ctx == &cache); }
uint64_t rattle_vk_present(void *ctx) { assert(ctx == &cache && drawn == total); drawn = 0; return 1; }
uint64_t rattle_vk_submit(void *ctx, const uint32_t *p, uint32_t bytes) {
    assert(ctx == &cache && bytes >= 28);
    stream_bytes += bytes;
    for (p += 7, bytes -= 28; bytes; p += 3 + p[2]/4) {
        assert(bytes >= 12 && p[2] <= bytes-12);
        bytes -= 12 + p[2];
        if (*p == 4) memset(uv, 0, sizeof uv);
        if (*p != 9 && *p != 12) { assert(*p <= 6); continue; }
        ++batches;
        assert(p[2] && p[2] <= 512 * 40 && !(p[2] % 40));
        for (unsigned i = 0; i < p[2]/40; ++i) {
            const uint32_t *q = p + 3 + 10*i;
            assert(drawn < total);
            int id = order[drawn++];
            if (id > 0) {
                assert(*p == 12 && p[1] && p[1] <= PHOTO_SLOTS && textures[p[1]-1] == (unsigned)id);
                assert(q[8] == 0x40800000 && q[9] == 0xbf800000); // radius 4, photo sampling
            } else if (id == -1000) assert(q[9] == 0x40000000); // softness 2
            else if (id < 0) assert(*p == 9 && q[4] && q[4] == uv[-id] && q[5] == (8 << 16 | 22));
            else assert(!q[5] && !q[9]);
        }
    }
    return 1;
}

static struct host host = {.width = 628, .height = 720, .dpi = 160, .font = 100};
static void event(unsigned op, unsigned a) { assert(rattle_entry((uint8_t *)&host, op, a, 0) == 1); }
static void show(void) {
    wire[length++] = 0;
    if (!host.engine) {
        host.model = malloc(sizeof wire);
        host.engine = malloc(rattle_entry(NULL, 0, 0, 0));
        event(1, 0);
        event(4, 0);
        event(2, 0);
    } else {
        memcpy(host.model, wire, length);
        event(19, length);
        event(6, 0);
    }
}

int main(void) {
    assert(tiles(2) == PHOTO_SLOTS && !tiles(2));
    photo_bytes = 0;
    unsigned cold = tiles(1);
    assert(!tiles(1));
    unsigned replaced = photo_bytes;
    printf("12 visible 128x128 photos, one leading insert: %u cold, %u RGBA bytes\n", cold, replaced);
    assert(cold == 1 && replaced == 128 * 128 * 4);
    panel();
    for (unsigned i = 1; i <= 6; i++) {
        for (unsigned j = 0; j < 8; j++) {
            uint32_t paint[] = {0xff102030, 0xff405060, 2 << 16 | 8};
            record(32, 0, 16 << 16 | 16, paint, sizeof paint);
            order[total++] = -1000;
            order[total++] = 0;
            photo(i);
        }
        text(i);
    }
    for (unsigned i = 7; i <= 134; ++i) text(i);
    show();
    enum { FRAMES = 120 };
    batches = stream_bytes = photo_bytes = mask_bytes = 0;
    clock_t start = clock();
    for (unsigned i = 0; i < FRAMES; i++) event(6, 0);
    printf("%u instances, %u warm frames: %u batches/frame, %u stream bytes/frame, %u texture bytes, %ld QEMU CPU us/frame\n",
           total, FRAMES, batches/FRAMES, stream_bytes/FRAMES, photo_bytes + mask_bytes,
           (long)((clock() - start) * 1000000 / CLOCKS_PER_SEC / FRAMES));
    assert(!photo_bytes && !mask_bytes);
    assert(batches == FRAMES * 12); // six photo runs interleaved with six atlas runs
    panel();
    for (unsigned i = 0; i < 540; ++i) photo(2);
    batches = 0;
    show();
    printf("540 repeated tiles across the batch limit: %u batches\n", batches);
    assert(batches == 2);
    panel();
    photo(1);
    photo(2);
    photo(1);
    for (unsigned i = 1; i <= 500; i++) text(i);
    show(); // atlas growth invalidates every old UV
    event(6, 0);
    mask_bytes = 0;
    event(6, 0);
    assert(!mask_bytes);
    event(8, 0);
    free(host.model);
    free(host.engine);
}
