// SPDX-License-Identifier: Apache-2.0
// Only the serial jobs worker performs requests. The cancellation listener
// lives for one transfer and can disconnect it without blocking the looper.
#include "http.h"
#include "jobs.h"
#include <endian.h>
#include <errno.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

enum { GET, POST, DOWNLOAD, OVERSIZE };
enum { HEADER = 9, CHUNK = 8192, MAX_FILE = 64 * 1024 * 1024 };

struct request {
    uint8_t kind;
    uint32_t timeout;
    char url[4097], arg[257];
    const jbyte *body;
    uint32_t length;
};

struct response {
    uint32_t status, size;
    uint8_t *body;
    int dir;
    char temporary[32];
};

static uint32_t word(const uint8_t *src) {
    uint32_t n;
    memcpy(&n, src, 4);
    return le32toh(n);
}

// NewStringUTF expects modified UTF-8. Only pass bounded printable ASCII;
// the POST body and the response are opaque bytes, not JNI strings.
static bool text(const uint8_t **p, const uint8_t *end, char *dst, size_t cap) {
    if (end - *p < 4) return false;
    uint32_t n = word(*p);
    *p += 4;
    if (!n || n >= cap || end - *p < n) return false;
    for (uint32_t i = 0; i < n; i++) {
        uint8_t c = (*p)[i];
        if (c < 32 || c > 126) return false;
        dst[i] = (char)c;
    }
    dst[n] = 0;
    *p += n;
    return true;
}

static bool parse(struct request *r, const uint8_t *src, uint32_t n) {
    if (n < 5 || n > JOB_CAP || *src > DOWNLOAD) return false;
    r->kind = *src;
    r->timeout = word(src + 1);
    const uint8_t *p = src + 5, *end = src + n;
    if (!r->timeout || r->timeout > 60000 || !text(&p, end, r->url, sizeof r->url)) return false;
    const char *host;
    if (!strncmp(r->url, "https://", 8)) host = r->url + 8;
#ifdef RATTLE_CLEARTEXT
    else if (!strncmp(r->url, "http://", 7)) host = r->url + 7;
#endif
    else return false;
    size_t authority = strcspn(host, "/?#");
    if (!authority || *host == ':' || memchr(host, '@', authority) || strpbrk(host, " \\")) return false;
    if (r->kind != GET && !text(&p, end, r->arg, sizeof r->arg)) return false;
    if (r->kind == DOWNLOAD) {
        size_t len = strspn(r->arg, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789._-");
        if (r->arg[0] == '.' || len > 128 || r->arg[len]) return false;
    }
    r->body = (const jbyte *)p;
    r->length = end - p;
    return r->kind == POST || !r->length;
}

// Use a private namespace separate from snapshots, databases and hot modules.
// Never follow an existing link or truncate the previous good download.
static int create_file(const char *files, struct response *out) {
    if (!files) return -1;
    int parent = open(files, O_DIRECTORY | O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    if (parent < 0) return -1;
    if (!mkdirat(parent, "downloads", 0700) || errno == EEXIST)
        out->dir = openat(parent, "downloads", O_DIRECTORY | O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    close(parent);
    if (out->dir < 0) return -1;
    uint64_t nonce;
    arc4random_buf(&nonce, sizeof nonce);
    snprintf(out->temporary, sizeof out->temporary, ".part-%016llx", (unsigned long long)nonce);
    int fd = openat(out->dir, out->temporary, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC | O_NOFOLLOW, 0600);
    if (fd < 0) { close(out->dir); out->dir = -1; }
    return fd;
}

static bool write_all(int fd, const uint8_t *data, size_t size) {
    while (size) {
        ssize_t n = TEMP_FAILURE_RETRY(write(fd, data, size));
        if (n <= 0) return false;
        data += n;
        size -= n;
    }
    return true;
}

struct watch {
    struct http_job *job;
    struct timespec deadline;
    jobject connection; // global, deleted on the worker after joining
    jmethodID disconnect;
    bool done;
};

static void *interrupt(void *arg) {
    struct watch *w = arg;
    struct http_job *job = w->job;
    pthread_mutex_lock(job->lock);
    while (!w->done && !job->cancelled) {
        int rc = pthread_cond_timedwait(job->wake, job->lock, &w->deadline);
        if (rc && !w->done && !job->cancelled) jobs_timeout(job->queue);
    }
    bool abort = !w->done;
    pthread_mutex_unlock(job->lock);
    if (abort) {
        JNIEnv *e;
        if ((*job->vm)->AttachCurrentThread(job->vm, (void *)&e, NULL) == JNI_OK) {
            (*e)->CallVoidMethod(e, w->connection, w->disconnect);
            if ((*e)->ExceptionCheck(e)) (*e)->ExceptionClear(e);
            (*job->vm)->DetachCurrentThread(job->vm);
        }
    }
    return NULL;
}

#define CLASS(c, name) jclass c = (*e)->FindClass(e, name); if (!c) goto failed
#define METHOD(c, m, sig) jmethodID m = (*e)->GetMethodID(e, c, #m, sig); if (!m) goto failed
#define OBJ(o, m, ...) (*e)->CallObjectMethod(e, o, m, ##__VA_ARGS__)
#define VOID(o, m, ...) (*e)->CallVoidMethod(e, o, m, ##__VA_ARGS__)
#define CHECK(call) do { call; if ((*e)->ExceptionCheck(e)) goto failed; } while (0)

// Never print Java exception messages: they can contain the request URL.
static int failure(JNIEnv *e) {
    jthrowable ex = (*e)->ExceptionOccurred(e);
    if (!ex) return HTTP_NETWORK;
    (*e)->ExceptionClear(e);
    jclass timeout = (*e)->FindClass(e, "java/net/SocketTimeoutException");
    if (!timeout) { (*e)->ExceptionClear(e); return HTTP_NETWORK; }
    if ((*e)->IsInstanceOf(e, ex, timeout)) return HTTP_TIMEOUT;
    jclass malformed = (*e)->FindClass(e, "java/net/MalformedURLException");
    if (!malformed) { (*e)->ExceptionClear(e); return HTTP_NETWORK; }
    return (*e)->IsInstanceOf(e, ex, malformed) ? HTTP_INVALID : HTTP_NETWORK;
}

static int transfer(JNIEnv *e, struct watch *w, jclass http, const struct request *r, struct response *out) {
    jobject conn = w->connection, stream = NULL;
    jmethodID close_stream = NULL;
    int fd = -1, result = HTTP_NETWORK;
    if (w->job->cancelled) return result;
    if (r->kind == POST) {
        CLASS(output, "java/io/OutputStream");
        METHOD(output, close, "()V");
        METHOD(output, write, "([B)V");
        METHOD(http, getOutputStream, "()Ljava/io/OutputStream;");
        close_stream = close;
        jbyteArray bytes = (*e)->NewByteArray(e, r->length);
        if (!bytes) goto failed;
        if (r->length) CHECK((*e)->SetByteArrayRegion(e, bytes, 0, r->length, r->body));
        CHECK(stream = OBJ(conn, getOutputStream));
        if (w->job->cancelled) goto failed;
        CHECK(VOID(stream, write, bytes));
        CHECK(VOID(stream, close));
        stream = NULL;
    }
    if (w->job->cancelled) goto failed;
    METHOD(http, getResponseCode, "()I");
    CHECK(out->status = (*e)->CallIntMethod(e, conn, getResponseCode));
    if (out->status < 100 || out->status > 599 || w->job->cancelled) goto failed;
    bool file = r->kind == DOWNLOAD;
    // A redirect, error or unsolicited partial response never replaces a file.
    if (file && (out->status < 200 || out->status >= 300 || out->status == 206)) return HTTP_FILE;
    uint32_t limit = file ? MAX_FILE : JOB_CAP - HEADER;
    jlong expected = 0;
    if (out->status >= 200 && out->status != 204 && out->status != 205 && out->status != 304) {
        METHOD(http, getContentLengthLong, "()J");
        CHECK(expected = (*e)->CallLongMethod(e, conn, getContentLengthLong));
        if (expected > limit) return HTTP_TOO_LARGE;
    }
    if (file) {
        fd = create_file(w->job->files, out);
        if (fd < 0) return HTTP_STORAGE;
    }
    if (expected != 0) {
        CLASS(input, "java/io/InputStream");
        METHOD(input, close, "()V");
        METHOD(input, read, "([B)I");
        METHOD(http, getInputStream, "()Ljava/io/InputStream;");
        METHOD(http, getErrorStream, "()Ljava/io/InputStream;");
        close_stream = close;
        CHECK(stream = OBJ(conn, out->status >= 400 ? getErrorStream : getInputStream));
        // getErrorStream may return null when the server sent no error body.
        if (!stream && out->status < 400) goto failed;
        jbyteArray chunk = (*e)->NewByteArray(e, CHUNK);
        if (!chunk) goto failed;
        while (stream && !w->job->cancelled) {
            jint count;
            CHECK(count = (*e)->CallIntMethod(e, stream, read, chunk));
            if (count == -1) break;
            if (count <= 0 || count > CHUNK) goto failed;
            if ((uint32_t)count > limit - out->size) { result = HTTP_TOO_LARGE; goto finish; }
            uint8_t *dst = file ? out->body : out->body + out->size;
            CHECK((*e)->GetByteArrayRegion(e, chunk, 0, count, (jbyte *)dst));
            if (file && !write_all(fd, dst, count)) { result = HTTP_STORAGE; goto finish; }
            out->size += count;
        }
    }
    if (w->job->cancelled || (expected >= 0 && out->size != expected)) goto failed;
    result = file ? HTTP_FILE : HTTP_BODY;
    goto finish;
failed:
    result = failure(e);
finish:
    if (stream) {
        VOID(stream, close_stream);
        if ((*e)->ExceptionCheck(e)) {
            int error = failure(e);
            if (result == HTTP_BODY || result == HTTP_FILE) result = error;
        }
    }
    if (fd >= 0) {
        if (result == HTTP_FILE && fsync(fd)) result = HTTP_STORAGE;
        if (close(fd) && result == HTTP_FILE) result = HTTP_STORAGE;
    }
    return result;
}

static int exchange(JNIEnv *e, struct watch *w, const struct request *r, struct response *out) {
    jobject conn = NULL;
    int result;
    CLASS(url, "java/net/URL");
    CLASS(http, "java/net/HttpURLConnection");
    jmethodID init = (*e)->GetMethodID(e, url, "<init>", "(Ljava/lang/String;)V");
    if (!init) goto failed;
    METHOD(url, openConnection, "()Ljava/net/URLConnection;");
    METHOD(http, disconnect, "()V");
    METHOD(http, setInstanceFollowRedirects, "(Z)V");
    METHOD(http, setUseCaches, "(Z)V");
    METHOD(http, setConnectTimeout, "(I)V");
    METHOD(http, setReadTimeout, "(I)V");
    jstring spec = (*e)->NewStringUTF(e, r->url);
    if (!spec) goto failed;
    jobject u;
    CHECK(u = (*e)->NewObject(e, url, init, spec));
    CHECK(conn = OBJ(u, openConnection));
    if (!(*e)->IsInstanceOf(e, conn, http)) return HTTP_INVALID;
    CHECK(VOID(conn, setInstanceFollowRedirects, JNI_FALSE));
    CHECK(VOID(conn, setUseCaches, JNI_FALSE));
    CHECK(VOID(conn, setConnectTimeout, (jint)r->timeout));
    CHECK(VOID(conn, setReadTimeout, (jint)r->timeout));
    if (r->kind == POST) {
        METHOD(http, setRequestMethod, "(Ljava/lang/String;)V");
        METHOD(http, setDoOutput, "(Z)V");
        METHOD(http, setFixedLengthStreamingMode, "(I)V");
        METHOD(http, setRequestProperty, "(Ljava/lang/String;Ljava/lang/String;)V");
        jstring method = (*e)->NewStringUTF(e, "POST");
        if (!method) goto failed;
        CHECK(VOID(conn, setRequestMethod, method));
        jstring name = (*e)->NewStringUTF(e, "Content-Type");
        if (!name) goto failed;
        jstring value = (*e)->NewStringUTF(e, r->arg);
        if (!value) goto failed;
        CHECK(VOID(conn, setRequestProperty, name, value));
        CHECK(VOID(conn, setDoOutput, JNI_TRUE));
        CHECK(VOID(conn, setFixedLengthStreamingMode, (jint)r->length));
    }
    w->disconnect = disconnect;
    w->connection = (*e)->NewGlobalRef(e, conn);
    if (!w->connection) goto failed;
    pthread_t listener;
    if (!pthread_create(&listener, NULL, interrupt, w)) {
        result = transfer(e, w, http, r, out);
        pthread_mutex_lock(w->job->lock);
        w->done = true;
        pthread_cond_signal(w->job->wake);
        pthread_mutex_unlock(w->job->lock);
        pthread_join(listener, NULL);
    } else result = HTTP_NETWORK;
    (*e)->DeleteGlobalRef(e, w->connection);
    goto finish;
failed:
    result = failure(e);
finish:
    if (conn) {
        VOID(conn, disconnect);
        if ((*e)->ExceptionCheck(e)) (*e)->ExceptionClear(e);
    }
    return result;
}

uint32_t http_run(struct http_job *job, uint8_t *scratch, uint32_t length) {
    uint8_t *reply = scratch + JOB_CAP;
    struct request r;
    if (!parse(&r, scratch, length)) {
        reply[0] = length == 1 && *scratch == OVERSIZE ? HTTP_TOO_LARGE : HTTP_INVALID;
        return 1;
    }
    if (job->cancelled) return 0;
    struct watch w = {.job = job};
    clock_gettime(CLOCK_MONOTONIC, &w.deadline);
    w.deadline.tv_nsec += (long)(r.timeout % 1000) * 1000000;
    w.deadline.tv_sec += r.timeout / 1000 + w.deadline.tv_nsec / 1000000000;
    w.deadline.tv_nsec %= 1000000000;
    struct response out = {.body = reply + HEADER, .dir = -1};
    JNIEnv *e;
    int result = HTTP_NETWORK;
    if ((*job->vm)->AttachCurrentThread(job->vm, (void *)&e, NULL) == JNI_OK) {
        result = exchange(e, &w, &r, &out);
        // This native thread attaches only for this request. Detach also
        // releases every local reference, including on exceptional exits.
        (*job->vm)->DetachCurrentThread(job->vm);
    }
    // Serialize the file commit with replacement, timeout and destruction.
    // Never touch reply[0] after a timeout: its reader may already be awake.
    pthread_mutex_lock(job->lock);
    if (!job->cancelled) {
        struct timespec now;
        clock_gettime(CLOCK_MONOTONIC, &now);
        if (now.tv_sec > w.deadline.tv_sec ||
            (now.tv_sec == w.deadline.tv_sec && now.tv_nsec >= w.deadline.tv_nsec)) result = HTTP_TIMEOUT;
        if (out.dir >= 0 && result == HTTP_FILE && renameat(out.dir, out.temporary, out.dir, r.arg))
            result = HTTP_STORAGE;
        reply[0] = result;
    }
    bool discard = job->cancelled || result != HTTP_FILE;
    pthread_mutex_unlock(job->lock);
    if (out.dir >= 0) {
        if (discard) unlinkat(out.dir, out.temporary, 0);
        close(out.dir);
    }
    if (job->cancelled || result > HTTP_FILE) return 1;
    uint32_t status = htole32(out.status), size = htole32(out.size);
    memcpy(reply + 1, &status, 4);
    memcpy(reply + 5, &size, 4);
    return HEADER + (result == HTTP_BODY ? out.size : 0);
}
