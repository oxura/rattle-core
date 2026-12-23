// SPDX-License-Identifier: Apache-2.0
// One device lane, independent of the worker pool. Only the render looper
// touches model bytes. The framework calls completeDevice on the UI thread.
#include "activity.h"
#include "device.h"
#include "jobs.h"
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <sys/eventfd.h>
#include <sys/stat.h>
#include <unistd.h>

enum { PHOTO_NAME = 43, PHOTO_LIMIT = 8 << 20 };
enum { CAMERA = 1, GALLERY, NOTIFY, LOCATION, MAP, COARSE, FINE, NOTIFICATIONS, OVERSIZE, REMOVE, HAPTIC, OPEN_TEXT, NEXT_TEXT, CREATE_TEXT, WRITE_TEXT, CLOSE_TEXT };
enum { INVALID = 1, UNAVAILABLE = 4, TOO_LARGE = 5, DISABLED = 7, PHOTO = 10, APPROXIMATE, PRECISE, TEXT_CHUNK };

struct device {
    int ready;
    jmethodID submit;
    pthread_mutex_t lock;
    uint64_t generation;
    uint32_t id, size;
    uint8_t result[JOB_CAP];
};

static bool photo_name(const char *name) {
    if (memcmp(name, "device-", 7) || memcmp(name + 39, ".jpg", 4)) return false;
    for (int i = 7; i < 39; ++i) {
        char c = name[i];
        if (!(c >= '0' && c <= '9') && !(c >= 'a' && c <= 'f')) return false;
    }
    return true;
}

static int photos(const char *files) {
    int dir = open(files, O_DIRECTORY | O_RDONLY | O_CLOEXEC);
    if (dir < 0) return -1;
    int fd = openat(dir, "photos", O_DIRECTORY | O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    close(dir);
    return fd;
}

int device_photo(const char *files, const char *name) {
    if (strlen(name) != PHOTO_NAME || !photo_name(name)) return -1;
    int dir = photos(files);
    if (dir < 0) return -1;
    int fd = openat(dir, name, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    close(dir);
    if (fd < 0) return -1;
    struct stat st;
    if (!fstat(fd, &st) && S_ISREG(st.st_mode) && st.st_size > 0 && st.st_size <= PHOTO_LIMIT) return fd;
    close(fd);
    return -1;
}

// The picker may have finished between a page change and the looper wakeup.
// A private copy not yet handed to the model still belongs to the request.
static void discard(struct host *h, struct device *q) {
    if (q->size && q->result[0] == PHOTO) {
        int dir = photos(h->app->activity->internalDataPath);
        if (dir >= 0) {
            unlinkat(dir, (const char *)q->result + 1, 0);
            close(dir);
        }
    }
    q->size = 0;
}

static bool raised(JNIEnv *e) {
    if (!(*e)->ExceptionCheck(e)) return false;
    (*e)->ExceptionClear(e);
    return true;
}

// No Java handles are retained. The Activity retires all callbacks before
// super.onDestroy() asks the native looper to close this queue.
static jboolean complete_device(JNIEnv *e, jclass cls, jlong handle, jlong generation, jint status,
                                jint lat, jint lon, jint accuracy, jstring photo, jbyteArray chunk, jint length) {
    (void)cls;
    struct device *q = (void *)(uintptr_t)handle;
    pthread_mutex_lock(&q->lock);
    bool accept = q->id && !q->size && q->generation == (uint64_t)generation;
    if (accept) {
        q->size = 1;
        if (status == PHOTO) {
            char *name = (char *)q->result + 1;
            if (photo && (*e)->GetStringUTFLength(e, photo) == PHOTO_NAME &&
                         (*e)->GetStringLength(e, photo) == PHOTO_NAME) {
                (*e)->GetStringUTFRegion(e, photo, 0, PHOTO_NAME, name);
                name[PHOTO_NAME] = 0;
                if (!raised(e) && photo_name(name)) q->size += PHOTO_NAME;
            }
            if (q->size == 1) { status = INVALID; accept = false; }
        } else if (status == TEXT_CHUNK) {
            if (!chunk || length < 0 || length > JOB_CAP - 1 || length > (*e)->GetArrayLength(e, chunk)) {
                status = INVALID;
            } else {
                if (length) (*e)->GetByteArrayRegion(e, chunk, 0, length, (jbyte *)q->result + 1);
                if (raised(e)) status = INVALID;
                else q->size += length;
            }
        } else if (status == APPROXIMATE || status == PRECISE) {
            int32_t point[] = { lat, lon, accuracy };
            memcpy(q->result + 1, point, sizeof point);
            q->size += sizeof point;
        }
        q->result[0] = status;
        if (TEMP_FAILURE_RETRY(eventfd_write(q->ready, 1)) < 0 && errno != EAGAIN)
            ERROR("Cannot deliver device response");
    }
    pthread_mutex_unlock(&q->lock);
    return accept;
}

static int deliver(int fd, int events, void *arg) {
    (void)events;
    struct host *h = arg;
    struct device *q = h->device;
    eventfd_t count;
    if (TEMP_FAILURE_RETRY(eventfd_read(fd, &count)) < 0) return 1;
    pthread_mutex_lock(&q->lock);
    uint32_t id = q->id, n = q->size;
    if (n) {
        memcpy(h->model, q->result, n);
        q->size = q->id = 0;
    }
    pthread_mutex_unlock(&q->lock);
    if (n) job_result(h, id, n);
    return 1;
}

static struct device *open_device(struct host *h) {
    JNIEnv *e = h->env;
    jclass cls = (*e)->GetObjectClass(e, h->app->activity->clazz);
    if (raised(e) || !cls) return NULL;
    jmethodID submit = (*e)->GetMethodID(e, cls, "submitDevice", "(JJIII[B[B)V");
    JNINativeMethod method = { "completeDevice", "(JJIIIILjava/lang/String;[BI)Z", (void *)complete_device };
    bool ok = !raised(e) && submit && (*e)->RegisterNatives(e, cls, &method, 1) == JNI_OK;
    (*e)->DeleteLocalRef(e, cls);
    if (raised(e) || !ok) return NULL;
    struct device *q = calloc(1, sizeof *q);
    if (!q) return NULL;
    q->submit = submit;
    q->ready = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
    if (q->ready >= 0) {
        if (!pthread_mutex_init(&q->lock, NULL)) {
            if (ALooper_addFd(ALooper_forThread(), q->ready, ALOOPER_POLL_CALLBACK,
                              ALOOPER_EVENT_INPUT, deliver, h) == 1) return q;
            pthread_mutex_destroy(&q->lock);
        }
        close(q->ready);
    }
    free(q);
    return NULL;
}

static uint32_t word(const uint8_t *p) {
    uint32_t value;
    memcpy(&value, p, sizeof value);
    return value;
}

// Validate before posting to Android. A negative operation reports an error
// through the same asynchronous path and still retires the previous request.
static int operation(const uint8_t *p, uint32_t n) {
    static const uint16_t requires[] = { 0, 1, 2, 4, 8, 16, 8, 8, 4, 4, 1 | 2, 64, 256, 256, 256, 256, 256 };
    if (!n || n > JOB_CAP || !*p || *p >= sizeof requires / sizeof *requires) return -INVALID;
    if (!(RATTLE_DEVICE & requires[*p])) return -DISABLED;
    switch (*p) {
        case NOTIFY: {
            if (n < 9) return -INVALID;
            uint32_t title = word(p + 1);
            if (!title || title > n - 9 || word(p + 5 + title) != n - 9 - title) return -INVALID;
            if (title > 256 || n - 9 - title > 2048) return -TOO_LARGE;
            break;
        }
        case MAP: {
            if (n != 9) return -INVALID;
            int32_t lat = word(p + 1), lon = word(p + 5);
            if (lat < -90000000 || lat > 90000000 || lon < -180000000 || lon > 180000000) return -INVALID;
            break;
        }
        case REMOVE:
            if (n != 1 + PHOTO_NAME || !photo_name((const char *)p + 1)) return -INVALID;
            break;
        case WRITE_TEXT: break;
        case OVERSIZE: return -TOO_LARGE;
        default: if (n != 1) return -INVALID;
    }
    return *p;
}

static jbyteArray bytes(JNIEnv *e, const uint8_t *p, uint32_t n) {
    jbyteArray a = (*e)->NewByteArray(e, n);
    if (a && n) (*e)->SetByteArrayRegion(e, a, 0, n, (const jbyte *)p);
    return a;
}

uint32_t device_request(struct host *h, uint32_t id, uint32_t n) {
    if (!id && !device_busy(h)) return 1;
    if (!h->device) h->device = open_device(h);
    struct device *q = h->device;
    if (!q) return 0;
    pthread_mutex_lock(&q->lock);
    discard(h, q);
    jlong generation = ++q->generation;
    q->id = id;
    pthread_mutex_unlock(&q->lock);

    JNIEnv *e = h->env;
    const uint8_t *p = h->model;
    int op = id ? operation(p, n) : 0;
    jbyteArray a = NULL, b = NULL;
    jint lat = 0, lon = 0;
    if (op == MAP) {
        lat = word(p + 1);
        lon = word(p + 5);
    } else if (op == NOTIFY) {
        uint32_t size = word(p + 1);
        a = bytes(e, p + 5, size);
        if (!(*e)->ExceptionCheck(e)) b = bytes(e, p + 9 + size, n - 9 - size);
    } else if (op == REMOVE) a = bytes(e, p + 1, PHOTO_NAME);
    else if (op == WRITE_TEXT) a = bytes(e, p + 1, n - 1);
    jlong handle = (jlong)(uintptr_t)q;
    if (!(*e)->ExceptionCheck(e))
        (*e)->CallVoidMethod(e, h->app->activity->clazz, q->submit, handle, generation, op, lat, lon, a, b);
    if (a) (*e)->DeleteLocalRef(e, a);
    if (b) (*e)->DeleteLocalRef(e, b);
    if (raised(e) && id) complete_device(e, NULL, handle, generation, UNAVAILABLE, 0, 0, 0, NULL, NULL, 0);
    return 1;
}

bool device_busy(struct host *h) {
    struct device *q = h->device;
    return q && q->id;
}

void device_close(struct host *h) {
    struct device *q = h->device;
    if (!q) return;
    ALooper_removeFd(ALooper_forThread(), q->ready);
    close(q->ready);
    discard(h, q);
    pthread_mutex_destroy(&q->lock);
    free(q);
    h->device = NULL;
}
