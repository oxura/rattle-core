// SPDX-License-Identifier: Apache-2.0
// Android's public SQLiteDatabase API owns the connection and journal. The
// app owns each record's payload and all bytes after the last record.
#include "activity.h"
#include "database.h"
#include "jobs.h"
#include <endian.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#include <zlib.h>

enum { CAP = 65536, HEADER = 12, ROW = 10, SCHEMA = 2, PAGED = 3 };
#define RECORDS 0xdb010000u

static uint32_t word(const uint8_t *p) {
    uint32_t n;
    memcpy(&n, p, sizeof n);
    return le32toh(n);
}

static void put(uint8_t *p, uint32_t n) {
    uint32_t encoded = htole32(n);
    memcpy(p, &encoded, sizeof encoded);
}

static uint32_t row_size(const uint8_t *row) {
    return ROW + row[8] + (row[9] << 8);
}

// Validate the whole index before opening a write transaction. The length
// prefix is local to one row; the remaining tail need not be self-describing.
static uint32_t tail_offset(const uint8_t *data, uint32_t size) {
    if (size < HEADER || size > CAP || (word(data + 8) & 0xffff0000u) != RECORDS) return 0;
    uint32_t count = word(data + 8) & 0xffff, last = word(data + 4);
    uint32_t at = HEADER, previous = 0;
    for (uint32_t i = 0; i < count; i++) {
        if (size - at < ROW) return 0;
        uint32_t id = word(data + at), n = row_size(data + at);
        if (id <= previous || id > last || n > size - at) return 0;
        previous = id;
        at += n;
    }
    return at;
}

struct sql {
    JNIEnv *e;
    jobject db;
    jmethodID begin, success, end, version, set_version, exec, query, compile;
    jmethodID next, type, number, blob, bind_long, bind_blob, execute;
};

static bool failed(JNIEnv *e) {
    if (!(*e)->ExceptionCheck(e)) return false;
    (*e)->ExceptionClear(e);
    ERROR("SQLite operation failed");
    return true;
}

static bool close_object(JNIEnv *e, jobject object) {
    jclass cls = (*e)->GetObjectClass(e, object);
    if (!cls) { failed(e); return false; }
    jmethodID close = (*e)->GetMethodID(e, cls, "close", "()V");
    if (close) (*e)->CallVoidMethod(e, object, close);
    (*e)->DeleteLocalRef(e, cls);
    return !failed(e) && close;
}

void database_close(struct host *h) {
    if (!h->database) return;
    JNIEnv *e = h->env;
    close_object(e, h->database);
    (*e)->DeleteGlobalRef(e, h->database);
    h->database = NULL;
}

// Do not open a missing file on read, or hand a truncated/non-SQLite file
// to the framework's default corruption handler (which may delete it).
static int connect_db(struct host *h, bool create) {
    if (h->database) return 1;
    JNIEnv *e = h->env;
    jobject context = h->app->activity->clazz;
    jclass cls = (*e)->GetObjectClass(e, context);
    if (!cls) return -1;
    jmethodID path = (*e)->GetMethodID(e, cls, "getDatabasePath", "(Ljava/lang/String;)Ljava/io/File;");
    if (!path) return -1;
    jstring name = (*e)->NewStringUTF(e, "rattle.db");
    if (!name) return -1;
    jobject file = (*e)->CallObjectMethod(e, context, path, name);
    if (failed(e) || !file) return -1;
    jclass f = (*e)->GetObjectClass(e, file);
    if (!f) return -1;
    jmethodID absolute = (*e)->GetMethodID(e, f, "getAbsolutePath", "()Ljava/lang/String;");
    if (!absolute) return -1;
    jstring text = (*e)->CallObjectMethod(e, file, absolute);
    if (failed(e) || !text) return -1;
    const char *filename = (*e)->GetStringUTFChars(e, text, NULL);
    if (!filename) return -1;
    int fd = open(filename, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    int error = errno;
    (*e)->ReleaseStringUTFChars(e, text, filename);
    if (fd < 0) {
        if (error != ENOENT) return -1;
        if (!create) return -2;
    } else {
        uint8_t header[18];
        struct stat st;
        bool valid = fstat(fd, &st) == 0 && S_ISREG(st.st_mode) &&
                     read(fd, header, sizeof header) == sizeof header;
        close(fd);
        if (!valid || memcmp(header, "SQLite format 3", 16)) return -1;
        // SQLite uses big-endian page sizes, with 1 denoting 64 KiB.
        unsigned page = (header[16] << 8) | header[17];
        if (page == 1) page = 65536;
        if (page < 512 || (page & (page - 1)) || st.st_size % page) return -1;
    }
    jmethodID open_db = (*e)->GetMethodID(e, cls, "openOrCreateDatabase",
        "(Ljava/lang/String;ILandroid/database/sqlite/SQLiteDatabase$CursorFactory;)Landroid/database/sqlite/SQLiteDatabase;");
    if (!open_db) return -1;
    jobject db = (*e)->CallObjectMethod(e, context, open_db, name, 0, NULL);
    if (failed(e) || !db) return -1;
    h->database = (*e)->NewGlobalRef(e, db);
    if (!h->database) { failed(e); close_object(e, db); return -1; }
    return 1;
}

bool database_open(struct host *h) {
    if (h->database) return true;
    JNIEnv *e = h->env;
    if ((*e)->PushLocalFrame(e, 16) < 0) { failed(e); return false; }
    int result = connect_db(h, true);
    (*e)->PopLocalFrame(e, NULL);
    return !failed(e) && result > 0;
}

// Resolve methods once per snapshot, never per record. The only retained
// JNI reference is the owning Activity's database connection.
static bool methods(struct sql *s) {
    JNIEnv *e = s->e;
    jclass cls = (*e)->GetObjectClass(e, s->db);
    if (!cls) return false;
#define METHOD(field, name, signature) \
    if (!(s->field = (*e)->GetMethodID(e, cls, name, signature))) return false
    METHOD(begin, "beginTransaction", "()V");
    METHOD(success, "setTransactionSuccessful", "()V");
    METHOD(end, "endTransaction", "()V");
    METHOD(version, "getVersion", "()I");
    METHOD(set_version, "setVersion", "(I)V");
    METHOD(exec, "execSQL", "(Ljava/lang/String;)V");
    METHOD(query, "rawQuery", "(Ljava/lang/String;[Ljava/lang/String;)Landroid/database/Cursor;");
    METHOD(compile, "compileStatement", "(Ljava/lang/String;)Landroid/database/sqlite/SQLiteStatement;");
    cls = (*e)->FindClass(e, "android/database/Cursor");
    if (!cls) return false;
    METHOD(next, "moveToNext", "()Z");
    METHOD(type, "getType", "(I)I");
    METHOD(number, "getLong", "(I)J");
    METHOD(blob, "getBlob", "(I)[B");
    cls = (*e)->FindClass(e, "android/database/sqlite/SQLiteStatement");
    if (!cls) return false;
    METHOD(bind_long, "bindLong", "(IJ)V");
    METHOD(bind_blob, "bindBlob", "(I[B)V");
    METHOD(execute, "executeUpdateDelete", "()I");
#undef METHOD
    return true;
}

static bool exec(struct sql *s, const char *sql) {
    JNIEnv *e = s->e;
    jstring text = (*e)->NewStringUTF(e, sql);
    if (text) (*e)->CallVoidMethod(e, s->db, s->exec, text);
    return !failed(e) && text;
}

typedef jobject statement;

static jobject select_rows(struct sql *s, const char *sql, const uint32_t *args, int count,
                           const uint8_t *search, uint32_t n) {
    JNIEnv *e = s->e;
    jobjectArray params = NULL;
    if (count || n) {
        jclass cls = (*e)->FindClass(e, "java/lang/String");
        if (!cls) goto error;
        params = (*e)->NewObjectArray(e, count + (n != 0), cls, NULL);
        if (!params) goto error;
        for (int i = 0; i < count; i++) {
            char decimal[11];
            snprintf(decimal, sizeof decimal, "%u", args[i]);
            jstring value = (*e)->NewStringUTF(e, decimal);
            if (!value) goto error;
            (*e)->SetObjectArrayElement(e, params, i, value);
            (*e)->DeleteLocalRef(e, value);
            if (failed(e)) return NULL;
        }
        if (n) {
            // NewStringUTF takes *modified* UTF-8 and stops at NUL. The
            // application sends ordinary UTF-8, including supplementary text.
            jmethodID init = (*e)->GetMethodID(e, cls, "<init>", "([BLjava/lang/String;)V");
            if (!init) goto error;
            jbyteArray bytes = (*e)->NewByteArray(e, n);
            if (!bytes) goto error;
            (*e)->SetByteArrayRegion(e, bytes, 0, n, (const jbyte *)search);
            if (failed(e)) return NULL;
            jstring utf = (*e)->NewStringUTF(e, "UTF-8");
            if (!utf) goto error;
            jstring value = (*e)->NewObject(e, cls, init, bytes, utf);
            if (failed(e) || !value) return NULL;
            (*e)->SetObjectArrayElement(e, params, count, value);
            if (failed(e)) return NULL;
        }
    }
    jstring text = (*e)->NewStringUTF(e, sql);
    jobject c = text ? (*e)->CallObjectMethod(e, s->db, s->query, text, params) : NULL;
    return failed(e) ? NULL : c;
error:
    failed(e);
    return NULL;
}

static jobject query(struct sql *s, const char *sql) {
    return select_rows(s, sql, NULL, 0, NULL, 0);
}

static bool finish(struct sql *s, statement stmt) {
    return !stmt || close_object(s->e, stmt);
}

static bool set_version(struct sql *s, int version) {
    (*s->e)->CallVoidMethod(s->e, s->db, s->set_version, version);
    return !failed(s->e);
}

static int next(struct sql *s, jobject cursor) {
    JNIEnv *e = s->e;
    jboolean more = (*e)->CallBooleanMethod(e, cursor, s->next);
    return failed(e) ? -1 : more;
}

// Only a genuinely empty schema may import a legacy file. Never repair
// missing tables by creating new empty ones over a partial migration.
enum access_mode { LOAD, STORE, CHECK_ONLY };
static int schema(struct sql *s, enum access_mode mode) {
    JNIEnv *e = s->e;
    jint v = (*e)->CallIntMethod(e, s->db, s->version);
    if (failed(e) || v < 0 || v > PAGED) return -1;
    if (v == 0) {
        jobject c = query(s, "SELECT 1 FROM sqlite_master WHERE name <> 'android_metadata' LIMIT 1");
        if (!c) return -1;
        int found = next(s, c);
        if (!close_object(e, c) || found != 0) return -1;
        if (mode != STORE) return -2;
        if (!exec(s, "CREATE TABLE state(slot INTEGER PRIMARY KEY CHECK(slot=1),version INTEGER NOT NULL,"
                     "last_id INTEGER NOT NULL,row_count INTEGER NOT NULL,checksum INTEGER NOT NULL,tail BLOB NOT NULL)") ||
            !exec(s, "CREATE TABLE records(id INTEGER PRIMARY KEY,bucket INTEGER NOT NULL,payload BLOB NOT NULL)"))
            return -1;
    }
    if (mode != CHECK_ONLY && v < SCHEMA) {
        if (!exec(s, "CREATE INDEX records_by_bucket ON records(bucket,id)")) return -1;
        if (!set_version(s, SCHEMA)) return -1;
    }
    return v;
}

static bool number(struct sql *s, jobject cursor, int col, uint32_t *out) {
    JNIEnv *e = s->e;
    jint type = (*e)->CallIntMethod(e, cursor, s->type, col);
    if (failed(e) || type != 1) return false; // Cursor.FIELD_TYPE_INTEGER
    jlong value = (*e)->CallLongMethod(e, cursor, s->number, col);
    if (failed(e) || value < 0 || value > UINT32_MAX) return false;
    *out = value;
    return true;
}

static int blob(struct sql *s, jobject cursor, int col, uint8_t *out, uint32_t room) {
    JNIEnv *e = s->e;
    jint type = (*e)->CallIntMethod(e, cursor, s->type, col);
    if (failed(e) || type != 4) return -1; // Cursor.FIELD_TYPE_BLOB
    jbyteArray bytes = (*e)->CallObjectMethod(e, cursor, s->blob, col);
    if (failed(e) || !bytes) return -1;
    jsize n = (*e)->GetArrayLength(e, bytes);
    if ((uint32_t)n <= room && n) (*e)->GetByteArrayRegion(e, bytes, 0, n, (jbyte *)out);
    (*e)->DeleteLocalRef(e, bytes);
    return failed(e) || (uint32_t)n > room ? -1 : n;
}

static int read_model(struct sql *s, uint8_t *data) {
    // Reject oversized blobs as NULL before CursorWindow or getBlob can
    // materialize them. The aggregate snapshot bound is checked below.
    jobject state = query(s, "SELECT slot,version,last_id,row_count,checksum,"
        "CASE WHEN length(tail)<=65536 THEN tail END FROM state WHERE EXISTS "
        "(SELECT 1 FROM sqlite_master WHERE type='index' AND name='records_by_bucket' AND tbl_name='records') LIMIT 2");
    if (!state) return -1;
    uint32_t slot, version, last, count, checksum;
    jobject rows = NULL;
    int result = -1;
    if (next(s, state) != 1 || !number(s, state, 0, &slot) || slot != 1 ||
        !number(s, state, 1, &version) || !number(s, state, 2, &last) ||
        !number(s, state, 3, &count) || count > (CAP - HEADER) / ROW ||
        !number(s, state, 4, &checksum)) goto done;
    put(data, version);
    put(data + 4, last);
    put(data + 8, RECORDS | count);
    rows = query(s, "SELECT id,bucket,CASE WHEN length(payload)<=65536 THEN payload END "
                    "FROM records ORDER BY id LIMIT 6553");
    if (!rows) goto done;
    uint32_t at = HEADER, previous = 0;
    for (uint32_t i = 0; i < count; i++) {
        uint32_t id, bucket;
        if (CAP - at < ROW || next(s, rows) != 1 || !number(s, rows, 0, &id) ||
            id <= previous || id > last || !number(s, rows, 1, &bucket)) goto done;
        int n = blob(s, rows, 2, data + at + ROW, CAP - at - ROW);
        if (n < 0) goto done;
        put(data + at, id);
        put(data + at + 4, bucket);
        data[at + 8] = n;
        data[at + 9] = n >> 8;
        previous = id;
        at += ROW + n;
    }
    if (next(s, rows) != 0) goto done;
    int tail = blob(s, state, 5, data + at, CAP - at);
    if (tail < 0 || next(s, state) != 0) goto done;
    at += tail;
    if (crc32(0, data, at) == checksum) result = at;
done:
    if (rows && !close_object(s->e, rows)) result = -1;
    if (!close_object(s->e, state)) result = -1;
    return result;
}

// All SQL is constant. Only bind parameters carry model bytes. Reuse one
// statement per mutation kind and release the local byte array on every row.
static bool mutate(struct sql *s, jobject *stmt, const char *sql, const uint32_t *args, int count,
                   const uint8_t *data, uint32_t size, const uint8_t *index, uint32_t length) {
    JNIEnv *e = s->e;
    if (!*stmt) {
        jstring text = (*e)->NewStringUTF(e, sql);
        if (text) *stmt = (*e)->CallObjectMethod(e, s->db, s->compile, text);
        if (failed(e) || !*stmt) return false;
    }
    for (int i = 0; i < count; i++) {
        (*e)->CallVoidMethod(e, *stmt, s->bind_long, i + 1, (jlong)args[i]);
        if (failed(e)) return false;
    }
    for (int i = 0; data; i++) {
        jbyteArray bytes = (*e)->NewByteArray(e, size);
        if (!bytes) { failed(e); return false; }
        if (size) (*e)->SetByteArrayRegion(e, bytes, 0, size, (const jbyte *)data);
        if (failed(e)) return false;
        (*e)->CallVoidMethod(e, *stmt, s->bind_blob, count + 1 + i, bytes);
        (*e)->DeleteLocalRef(e, bytes);
        if (failed(e)) return false;
        data = index;
        index = NULL;
        size = length;
    }
    jint affected = (*e)->CallIntMethod(e, *stmt, s->execute);
    return !failed(e) && affected == 1;
}

static bool change(struct sql *s, jobject *stmt, const char *sql, const uint32_t *args, int count,
                   const uint8_t *data, uint32_t size) {
    return mutate(s, stmt, sql, args, count, data, size, NULL, 0);
}

#include "database_pages.h"

// Merge two validated primary-key scans. Navigation/cache-only saves need
// no record writes, and removing one key does not renumber any other row.
static bool write_model(struct sql *s, const uint8_t *old, const uint8_t *data, uint32_t size, uint32_t tail) {
    jobject remove = NULL, insert = NULL, update = NULL, state = NULL;
    bool ok = false;
    uint32_t count = word(data + 8) & 0xffff;
    uint32_t left = old ? word(old + 8) & 0xffff : 0, right = count;
    const uint8_t *before = old ? old + HEADER : NULL, *after = data + HEADER;
    while (left || right) {
        if (!right || (left && word(before) < word(after))) {
            uint32_t id = word(before);
            if (!change(s, &remove, "DELETE FROM records WHERE id=?", &id, 1, NULL, 0)) goto done;
            before += row_size(before);
            left--;
            continue;
        }
        bool existing = left && word(before) == word(after);
        uint32_t n = row_size(after);
        if (!existing || row_size(before) != n || memcmp(before, after, n)) {
            uint32_t keys[] = {word(after), word(after + 4)};
            const char *sql = existing ? "UPDATE records SET bucket=?2,payload=?3 WHERE id=?1"
                                       : "INSERT INTO records(id,bucket,payload) VALUES(?,?,?)";
            if (!change(s, existing ? &update : &insert, sql, keys, 2, after + ROW, n - ROW)) goto done;
        }
        if (existing) { before += row_size(before); left--; }
        after += n;
        right--;
    }
    uint32_t meta[] = {word(data), word(data + 4), count, crc32(0, data, size)};
    ok = change(s, &state, old ? "UPDATE state SET version=?,last_id=?,row_count=?,checksum=?,tail=? WHERE slot=1"
                               : "INSERT INTO state(slot,version,last_id,row_count,checksum,tail) VALUES(1,?,?,?,?,?)",
                meta, 4, data + tail, size - tail);
done:
    if (remove && !close_object(s->e, remove)) ok = false;
    if (insert && !close_object(s->e, insert)) ok = false;
    if (update && !close_object(s->e, update)) ok = false;
    if (state && !close_object(s->e, state)) ok = false;
    return ok;
}

static int transaction(struct sql *s, enum access_mode mode, uint8_t *model, uint32_t size, uint32_t tail) {
    int v = schema(s, mode);
    if (v < 0 || mode == CHECK_ONLY) return v;
    if (v == PAGED) return size ? -1 : paged_load(s, model);
    if (!size) return read_model(s, model);
    if (!v) return write_model(s, NULL, model, size, tail) ? 1 : -1;
    // An Android instance-state restore may have skipped database_load.
    // Check the existing snapshot before replacing even one of its rows.
    uint8_t *old = malloc(CAP);
    if (!old) return -1;
    int n = read_model(s, old);
    bool ok = n > 0 && word(old) == word(model) &&
        ((size == (uint32_t)n && !memcmp(old, model, size)) || write_model(s, old, model, size, tail));
    free(old);
    return ok ? 1 : -1;
}

static int snapshot(struct host *h, enum access_mode mode, uint32_t size, uint32_t tail) {
    JNIEnv *e = h->env;
    if ((*e)->PushLocalFrame(e, 48) < 0) { failed(e); return -1; }
    int result = connect_db(h, size != 0);
    if (result > 0) {
        struct sql s = {.e = e, .db = h->database};
        result = -1;
        if (!methods(&s)) goto done;
        (*e)->CallVoidMethod(e, s.db, s.begin);
        if (failed(e)) goto done;
        result = transaction(&s, mode, h->model, size, tail);
        // Every failure, including a failed migration or a later state
        // write, reaches endTransaction without setTransactionSuccessful.
        if (result > 0) {
            (*e)->CallVoidMethod(e, s.db, s.success);
            if (failed(e)) result = -1;
        }
        (*e)->CallVoidMethod(e, s.db, s.end);
    }
done:
    if (failed(e)) result = -1;
    (*e)->PopLocalFrame(e, NULL);
    return result;
}

static int run_page(struct sql *s, uint8_t *scratch, uint32_t n) {
    struct request request;
    if (!parse_request(&request, scratch, n)) return -DB_INVALID;
    int v = schema(s, STORE);
    if (v < 0) return -DB_STORAGE;
    uint8_t *old = NULL;
    int size = 0;
    if (v && v < PAGED) {
        // Only the migration traverses the old bounded table. Validate
        // its complete CRC and ordering before touching the new schema.
        old = malloc(CAP);
        if (!old || (size = read_model(s, old)) < 0) {
            free(old);
            return -DB_STORAGE;
        }
    }
    int result = page_transaction(s, &request, scratch + JOB_CAP, v, old, size);
    free(old);
    return result;
}

uint32_t database_run(JavaVM *vm, jobject database, uint8_t *scratch, uint32_t n) {
    JNIEnv *e;
    int result = -DB_STORAGE;
    if (!vm || !database || (*vm)->AttachCurrentThread(vm, &e, NULL) != JNI_OK) goto done;
    struct sql s = {.e = e, .db = database};
    if (methods(&s)) {
        (*e)->CallVoidMethod(e, s.db, s.begin);
        if (!failed(e)) {
            result = run_page(&s, scratch, n);
            if (result > 0) {
                (*e)->CallVoidMethod(e, s.db, s.success);
                if (failed(e)) result = -DB_STORAGE;
            }
            (*e)->CallVoidMethod(e, s.db, s.end);
        }
    }
    if (failed(e)) result = -DB_STORAGE;
    (*vm)->DetachCurrentThread(vm);
done:
    if (result > 0) return result;
    scratch[JOB_CAP] = (uint8_t)-result;
    return 1;
}

bool database_missing(struct host *h) {
    return snapshot(h, CHECK_ONLY, 0, 0) == -2;
}

int64_t database_load(struct host *h) {
    return snapshot(h, LOAD, 0, 0);
}

int database_store(struct host *h, uint32_t size) {
    // Reject a paged session before *opening* a missing database. Only a
    // complete, tagged snapshot can bootstrap from legacy instance state.
    uint32_t tail = tail_offset(h->model, size);
    return tail ? snapshot(h, STORE, size, tail) : -1;
}
