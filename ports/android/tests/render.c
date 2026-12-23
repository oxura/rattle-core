// SPDX-License-Identifier: Apache-2.0
// Replay production Rattle frames and image-cache requests at the platform
// boundaries. No JNI decoder or graphics driver is involved in these counts.
#include <assert.h>
#include <stdio.h>
#include <time.h>
#include "../images.c"

static struct images cache = {.frame = 1, .budget = 1 << 20,
                             .lock = PTHREAD_MUTEX_INITIALIZER, .work = PTHREAD_COND_INITIALIZER};
static unsigned textures[PHOTO_SLOTS], photo_bytes;

// Account for allocations crossing the actual Rattle allocator boundary,
// independently of texture traffic or work done by the C test harness.
static unsigned allocs, frees, resizes;
extern void *__real_rattle_realloc(void *, size_t, size_t, size_t);
void *__wrap_rattle_realloc(void *block, size_t old, size_t size, size_t align) {
    ++resizes;
    return __real_rattle_realloc(block, old, size, align);
}
extern void *__real_rattle_alloc(size_t, size_t);
extern void __real_rattle_free(void *);
void *__wrap_rattle_alloc(size_t size, size_t align) {
    void *p = __real_rattle_alloc(size, align);
    if (p) ++allocs;
    return p;
}
void __wrap_rattle_free(void *p) {
    if (p) ++frees;
    __real_rattle_free(p);
}
struct images *__wrap_rattle_images(struct host *h) { assert(h->engine); return &cache; }
void __wrap_rattle_images_close(struct images *c) { assert(c == &cache); }

int32_t rattle_vk_photo(void *ctx, unsigned slot, unsigned w, unsigned h, const void *pixels) {
    assert(ctx == &cache && slot < PHOTO_SLOTS);
    textures[slot] = *(const uint8_t *)pixels;
    photo_bytes += w * h * 4;
    return 1;
}

void rattle_vk_release_photo(void *ctx, unsigned slot) {
    assert(ctx == &cache && slot < PHOTO_SLOTS && textures[slot]);
    textures[slot] = 0;
}

static void decoded(struct photo *p) {
    p->state = READY;
    p->width = p->height = 128;
    p->rgba = calloc(128 * 128, 4);
    *(uint8_t *)p->rgba = p->path[7];
}

// Move a full viewport by one tile. Finish each decode between frames;
// slot eviction, pinning, cache hits and pixel uploads run in images.c.
static unsigned tiles(unsigned first) {
    unsigned cold = 0;
    for (unsigned i = 0; i < PHOTO_SLOTS; i++) {
        uint8_t id = first + i;
        uint32_t t = rattle_photo(&cache, (uintptr_t)&cache, &id, 1);
        assert(rattle_photo(&cache, (uintptr_t)&cache, &id, 1) == t);
        if (!t) ++cold;
        else assert(t <= PHOTO_SLOTS && textures[t-1] == id);
    }
    uint8_t overflow = first + PHOTO_SLOTS;
    assert(rattle_photo(&cache, (uintptr_t)&cache, &overflow, 1) == UINT64_MAX);
    rattle_images_presented(&cache);
    for (unsigned i = 0; i < PHOTO_SLOTS; i++) {
        struct photo *p = &cache.photos[i];
        if (p->state == QUEUED) decoded(p);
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

// Positive = photo ID, negative = label ID, zero = shape, -1000/-1001 = shadows.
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
static unsigned age;
static struct { uint32_t active, x, bottom, w, h; } repair;
uint32_t rattle_vk_age(void *ctx) { assert(ctx == &cache); return age; }
uint64_t rattle_vk_present(void *ctx) {
    assert(ctx == &cache && drawn == (repair.active && !repair.w ? 0 : total));
    drawn = 0;
    return 1;
}
uint64_t rattle_vk_submit(void *ctx, const uint32_t *p, uint32_t bytes) {
    assert(ctx == &cache && bytes >= 28);
    memcpy(&repair, p, sizeof repair);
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
            else if (id == -1001) assert(q[5] >> 16 == 65535 && q[9] == 0x40800000);
            else if (id < 0) assert(q[4] && q[4] == uv[-id] && q[5] == (8 << 16 | 22));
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

static void moving(unsigned x) {
    panel();
    photo(2);
    uint32_t paint[] = {0x80102030, 0xff405060, 3};
    record(32, 100 << 16 | x, 20 << 16 | 20, paint, sizeof paint);
    order[total++] = 0;
    show();
}

static void shadow(unsigned x) {
    panel();
    photo(2);
    uint32_t effect[] = {0x88001122, 4 << 16 | 2, (uint32_t)(uint16_t)-8 << 16 | (uint16_t)-26, 2};
    record(61, 100 << 16 | x, 20 << 16 | 20, effect, sizeof effect);
    order[total++] = -1001;
    // Fully transparent stops must not cost a second instance.
    uint32_t clear[] = {0x00ffffff, 0x00112233, 2};
    record(32, 100 << 16 | x, 20 << 16 | 20, clear, sizeof clear);
    show();
}

static void damage(void) {
    host.left = 5;
    host.bottom = 7;
    age = 1;
    moving(10);
    assert(!repair.active); // inset / target change
    moving(40);
    // Row starts at (24, 12). Include both old and new bounds and account
    // for the bottom-origin repair box and the window's safe-area offset.
    assert(repair.active && repair.x <= 39 && repair.x + repair.w >= 89);
    assert(repair.bottom <= 595 && repair.bottom + repair.h >= 615);
    assert(repair.w < 60 && repair.h < 30);
    moving(100);
    age = 3;
    moving(150);
    assert(repair.active && repair.x <= 39 && repair.x + repair.w >= 199 && repair.h < 30);
    printf("Age 3, moving 20x20 overlay: repair %ux%u of %ux%u\n", repair.w, repair.h, host.width, host.height);
    age = 5;
    event(6, 0);
    assert(!repair.active); // older than the damage history
    age = 1;
    panel();
    photo(2);
    show();
    assert(repair.active && repair.x <= 179 && repair.x + repair.w >= 199 && repair.w < 30);
    event(6, 0);
    assert(repair.active && !repair.w && !repair.h);
    // An unchanged texture handle is not proof of unchanged pixels.
    for (unsigned i = 0; i < PHOTO_SLOTS; ++i) {
        if (textures[i] == 2) decoded(&cache.photos[i]);
    }
    photo_bytes = 0;
    event(6, 0);
    assert(!repair.active && photo_bytes == 128 * 128 * 4);
    event(6, 0);
    assert(repair.active && !repair.w); // this image already has the upload
    age = 3;
    event(6, 0);
    assert(!repair.active); // older images still need the uploaded pixels
    age = 1;
    shadow(40);
    shadow(120);
    assert(repair.active && repair.x <= 30 && repair.x + repair.w >= 156);
    assert(repair.bottom <= 590 && repair.bottom + repair.h >= 636);
    assert(repair.w < 140 && repair.h < 55);
    age = 0;
}

static void lookahead(void) {
    panel();
    photo(2);
    record(23, 2, 0, NULL, 0);
    record(25, 580, 100, NULL, 0);
    record(23, 3, 0, NULL, 0);
    record(25, 580, 100, NULL, 0);
    uint8_t payload[] = {4,0,0,0, 1,0,0,0, 99};
    record(50, 0, 16 << 16 | 16, payload, sizeof payload);
    photo_bytes = 0;
    show();
    struct photo *hint = &cache.photos[PHOTO_SLOTS];
    assert(!photo_bytes && hint->state == QUEUED && hint->path[7] == 99);
    hint->state = READING;
    event(6, 0); // repeated hint must not steal or requeue the in-flight slot
    assert(hint->state == READING && cache.photos[PHOTO_SLOTS+1].state == EMPTY);
    decoded(hint);
    panel();
    photo(99);
    show();
    assert(hint->state == EMPTY && !hint->rgba && photo_bytes == 128 * 128 * 4);
    cache.budget = 128 * 128 * 4;
    for (int i = 0; i < 6; ++i) event(6, 0);
    assert(cache.resident == cache.budget && photo_bytes == 128 * 128 * 4);
    printf("Preloaded tile: no visible miss; idle photo cache trimmed to %u bytes\n", cache.resident);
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
    const unsigned warm = allocs, growth = resizes;
    assert(warm > 0);
    batches = stream_bytes = photo_bytes = mask_bytes = 0;
    clock_t start = clock();
    for (unsigned i = 0; i < FRAMES; i++) event(6, 0);
    printf("%u instances, %u warm frames: %u batches/frame, %u stream bytes/frame, %u texture bytes, %ld QEMU CPU us/frame\n",
           total, FRAMES, batches/FRAMES, stream_bytes/FRAMES, photo_bytes + mask_bytes,
           (long)((clock() - start) * 1000000 / CLOCKS_PER_SEC / FRAMES));
    printf("Warm frame Rattle allocations: %u across %d frames\n", allocs - warm, FRAMES);
    assert(allocs == warm && resizes == growth && !photo_bytes && !mask_bytes);
    assert(batches == FRAMES * 6); // masks stay on the atlas beside each photo
    age = 3;
    batches = stream_bytes = 0;
    for (unsigned i = 0; i < FRAMES; i++) event(6, 0);
    printf("Unchanged age-3 frames: %u batches/frame, %u stream bytes/frame\n", batches/FRAMES, stream_bytes/FRAMES);
    assert(allocs == warm && resizes == growth && !batches && !photo_bytes && !mask_bytes && repair.active && !repair.w);
    age = 0;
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
    damage();
    lookahead();
    event(8, 0);
    assert(allocs == frees);
    printf("Rattle allocations at teardown: %u allocated, %u resized, %u freed\n", allocs, resizes, frees);
    for (unsigned alignment = 8; alignment <= 64; alignment *= 8) {
        unsigned char *block = __real_rattle_alloc(40, alignment);
        assert(block);
        memset(block, 0x5a, 40);
        block = __real_rattle_realloc(block, 40, 100, alignment);
        assert(block && !((uintptr_t)block % alignment) && block[39] == 0x5a);
        block = __real_rattle_realloc(block, 100, 11, alignment);
        assert(block && !((uintptr_t)block % alignment) && block[10] == 0x5a);
        block = __real_rattle_realloc(block, 11, 0, alignment);
        assert(block && !((uintptr_t)block % alignment));
        __real_rattle_free(block);
    }
    free(host.model);
    free(host.engine);
}
