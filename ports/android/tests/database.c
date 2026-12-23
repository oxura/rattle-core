// SPDX-License-Identifier: Apache-2.0
// cc -O2 -Wall -Wextra -Werror database.c -lsqlite3 -lz -o /tmp/db-test
// /tmp/db-test [--seed NEW_DB_PATH | --pipe]
// Exercise the same migration, transaction and query code as Android using
// a local SQLite connection. No emulator, JNI emulation or network needed.
#include <assert.h>
#include <stdlib.h>
#include <time.h>

#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <string.h>
#include <sqlite3.h>
#include <zlib.h>

enum { JOB_CAP = 32768, HEADER = 12, ROW = 10, PAGED = 3 };
#define RECORDS 0xdb010000u
struct sql { sqlite3 *db; int steps; };
typedef sqlite3_stmt *statement;

static void put(uint8_t *p, uint32_t n) {
    for (int i = 0; i < 4; i++) p[i] = n >> (i * 8);
}
static uint32_t word(const uint8_t *p) {
    return p[0] | p[1] << 8 | p[2] << 16 | (uint32_t)p[3] << 24;
}
static uint32_t row_size(const uint8_t *p) { return ROW + p[8] + (p[9] << 8); }
static bool exec(struct sql *s, const char *sql) { return sqlite3_exec(s->db, sql, NULL, NULL, NULL) == SQLITE_OK; }
static bool set_version(struct sql *s, int version) {
    assert(version == PAGED);
    return exec(s, "PRAGMA user_version=3");
}
static statement query(struct sql *s, const char *sql) {
    statement stmt;
    assert(sqlite3_prepare_v2(s->db, sql, -1, &stmt, NULL) == SQLITE_OK);
    return stmt;
}
static statement select_rows(struct sql *s, const char *sql, const uint32_t *args, int count,
                             const uint8_t *search, uint32_t n) {
    statement stmt = query(s, sql);
    assert(sqlite3_bind_parameter_count(stmt) == count + (n != 0));
    for (int i = 0; i < count; ++i) {
        // SQLiteDatabase.rawQuery takes selectionArgs as Java strings.
        char text[11];
        snprintf(text, sizeof text, "%u", args[i]);
        assert(sqlite3_bind_text(stmt, i + 1, text, -1, SQLITE_TRANSIENT) == SQLITE_OK);
    }
    if (n) assert(sqlite3_bind_text(stmt, count + 1, (const char *)search, n, SQLITE_STATIC) == SQLITE_OK);
    return stmt;
}
static bool finish(struct sql *s, statement stmt) {
    if (stmt) s->steps += sqlite3_stmt_status(stmt, SQLITE_STMTSTATUS_VM_STEP, 0);
    return sqlite3_finalize(stmt) == SQLITE_OK;
}
static int next(struct sql *s, statement c) {
    (void)s;
    int rc = sqlite3_step(c);
    return rc == SQLITE_ROW ? 1 : rc == SQLITE_DONE ? 0 : -1;
}
static bool number(struct sql *s, statement c, int col, uint32_t *out) {
    (void)s;
    sqlite3_int64 n = sqlite3_column_int64(c, col);
    if (sqlite3_column_type(c, col) != SQLITE_INTEGER || n < 0 || n > UINT32_MAX) return false;
    *out = n;
    return true;
}
static int blob(struct sql *s, statement c, int col, uint8_t *out, uint32_t room) {
    (void)s;
    int n = sqlite3_column_bytes(c, col);
    if (sqlite3_column_type(c, col) != SQLITE_BLOB || (uint32_t)n > room) return -1;
    if (n) memcpy(out, sqlite3_column_blob(c, col), n);
    return n;
}
static bool mutate(struct sql *s, statement *stmt, const char *sql, const uint32_t *args, int count,
                   const uint8_t *data, uint32_t size, const uint8_t *index, uint32_t length) {
    if (!*stmt) *stmt = query(s, sql);
    else assert(sqlite3_reset(*stmt) == SQLITE_OK);
    for (int i = 0; i < count; ++i) assert(sqlite3_bind_int64(*stmt, i + 1, args[i]) == SQLITE_OK);
    if (data) assert(sqlite3_bind_blob(*stmt, count + 1, data, size, SQLITE_TRANSIENT) == SQLITE_OK);
    if (index) assert(sqlite3_bind_blob(*stmt, count + 2, index, length, SQLITE_TRANSIENT) == SQLITE_OK);
    return sqlite3_step(*stmt) == SQLITE_DONE && sqlite3_changes(s->db) == 1;
}
static bool change(struct sql *s, statement *stmt, const char *sql, const uint32_t *args, int count,
                   const uint8_t *data, uint32_t size) {
    return mutate(s, stmt, sql, args, count, data, size, NULL, 0);
}

#include "../database_pages.h"

static uint8_t in[JOB_CAP], out[JOB_CAP], legacy[65536], model[65536];
static uint32_t legacy_size;

static uint32_t scalar(struct sql *s, const char *sql) {
    statement c = query(s, sql);
    uint32_t n;
    assert(next(s, c) == 1 && number(s, c, 0, &n) && finish(s, c));
    return n;
}

static int transact(struct sql *s, uint32_t n) {
    struct request q;
    if (!parse_request(&q, in, n)) return -DB_INVALID;
    int v = scalar(s, "PRAGMA user_version");
    assert(exec(s, "BEGIN"));
    s->steps = 0;
    int result = page_transaction(s, &q, out, v, v == 2 ? legacy : NULL, legacy_size);
    assert(exec(s, result > 0 ? "COMMIT" : "ROLLBACK"));
    return result;
}

static uint32_t request(uint32_t revision, uint8_t action, uint32_t id, uint32_t key, const char *search) {
    put(in, 0xdb030001u);
    put(in + 4, 1);
    in[8] = 2;
    in[9] = 1;
    in[10] = 6;
    in[11] = 8;
    put(in + 12, revision);
    put(in + 16, UINT32_MAX);
    in[20] = 0;
    in[21] = 255;
    in[22] = 0;
    in[23] = action;
    put(in + 24, id);
    put(in + 28, key);
    put(in + 32, strlen(search));
    memcpy(in + DB_REQUEST, search, strlen(search));
    return DB_REQUEST + strlen(search);
}

static uint32_t text(uint8_t *at, const char *value) {
    put(at, strlen(value));
    memcpy(at + 4, value, strlen(value));
    return 4 + strlen(value);
}
static uint32_t trip(uint8_t *at, const char *title, const char *note, bool visited) {
    uint32_t n = text(at, title);
    n += text(at + n, note);
    put(at + n, 7);
    at[n + 4] = visited;
    return n + 5;
}
static uint8_t *summary(unsigned key) { return out + DB_PREFIX + word(out + 9) + 1 + DB_GROUP * key; }
static uint32_t row(unsigned i) {
    uint8_t *p = summary(6);
    assert(i < *p++);
    while (i--) p += row_size(p);
    return word(p);
}

static void initialize(struct sql *s) {
    assert(exec(s, "CREATE TABLE state(slot INTEGER PRIMARY KEY CHECK(slot=1),version INTEGER NOT NULL,"
        "last_id INTEGER NOT NULL,row_count INTEGER NOT NULL,checksum INTEGER NOT NULL,tail BLOB NOT NULL);"
        "CREATE TABLE records(id INTEGER PRIMARY KEY,bucket INTEGER NOT NULL,payload BLOB NOT NULL);"
        "CREATE INDEX records_by_bucket ON records(bucket,id)"));
}

static void fresh_store(void) {
    struct sql s = {0};
    assert(sqlite3_open(":memory:", &s.db) == SQLITE_OK);
    initialize(&s);
    uint32_t n = request(0, READ_PAGE, 0, 0, "");
    in[n++] = 5;
    in[n++] = 0;
    assert(transact(&s, n) > 0 && word(out + 1) == 1 && !*summary(6));
    assert(paged_load(&s, model) == HEADER + 2 && model[HEADER] == 5);
    n = request(1, PUT_ROW, 0, 5, "");
    n += trip(in + n, "Summit", "First visit", true);
    assert(transact(&s, n) > 0 && row(0) == 1 && word(summary(5) + 4) == 1);
    assert(exec(&s, "DROP TRIGGER records_changed"));
    assert(paged_load(&s, model) == -1);
    assert(sqlite3_close(s.db) == SQLITE_OK);
}

static void migrate_snapshot(struct sql *s) {
    put(legacy, 1);
    put(legacy + 4, 17); // Ten higher keys were previously deleted.
    put(legacy + 8, RECORDS | 1);
    put(legacy + HEADER, 7);
    put(legacy + HEADER + 4, 2);
    uint8_t *payload = legacy + HEADER + ROW;
    unsigned len = trip(payload, "Fuji sunrise", "Meet at 岸", true);
    legacy[HEADER + 8] = len;
    uint8_t *tail = payload + len;
    tail[0] = 2;
    tail[1] = 6;
    uint32_t n = 2;
    for (int i = 0; i < 6; ++i) n += text(tail + n, i == 2 ? "-7.5 °C · 08:15 UTC" : "");
    legacy_size = tail + n - legacy;
    uint32_t state[] = {crc32(0, legacy, legacy_size)};
    statement stmt = NULL;
    assert(change(s, &stmt, "INSERT INTO state VALUES(1,1,17,1,?,?)", state, 1, tail, n) && finish(s, stmt));
    stmt = NULL;
    assert(change(s, &stmt, "INSERT INTO records VALUES(7,2,?)", NULL, 0, payload, len) && finish(s, stmt));
    assert(exec(s, "PRAGMA user_version=2"));
    unsigned size = request(0, READ_PAGE, 0, 0, "");
    in[8] = 3; // Incompatible projection: roll back even the ALTER TABLEs.
    assert(transact(s, size) == -DB_STORAGE);
    assert(scalar(s, "PRAGMA user_version") == 2 && scalar(s, "SELECT count(*) FROM pragma_table_info('records')") == 3);
    in[8] = 2;
    assert(transact(s, size) > 0 && row(0) == 7 && word(out + 5) == 17 && word(summary(2) + 4) == 1);
    assert(paged_load(s, model) == HEADER + (int)n && word(model + 8) == RECORDS && !memcmp(model + HEADER, tail, n));
}

static void writes(struct sql *s) {
    unsigned size = request(1, PUT_ROW, 0, 0, "");
    size += trip(in + size, "First walk", "Safe to retry", false);
    assert(exec(s, "CREATE TRIGGER reject BEFORE UPDATE ON state BEGIN SELECT RAISE(ABORT,'full'); END"));
    assert(transact(s, size) == -DB_STORAGE);
    assert(scalar(s, "SELECT count(*) FROM records") == 1 && scalar(s, "SELECT sum(n) FROM totals") == 1);
    assert(exec(s, "DROP TRIGGER reject"));
    assert(transact(s, size) > 0 && row(0) == 18 && word(out + 1) == 2);
    assert(transact(s, size) == -DB_CONFLICT); // Lost completion: never duplicate an insert.
    size = request(2, PUT_ROW, 18, 0, "");
    size += trip(in + size, "Changed", "Revised", true);
    assert(transact(s, size) > 0 && word(summary(0) + 4) == 1);
    assert(transact(s, request(3, DELETE_ROW, 18, 0, "")) > 0 && row(0) == 7 && !word(summary(0)));
    assert(transact(s, request(4, DELETE_ROW, 18, 0, "")) == -DB_STORAGE);
    assert(transact(s, request(4, READ_PAGE, 0, 0, "Revised")) > 0 && !word(summary(0) + 8));
    put(in + 4, 2);
    assert(transact(s, DB_REQUEST + 7) == -DB_VERSION);
    assert(transact(s, DB_REQUEST - 1) == -DB_INVALID);
}

static void large_collection(struct sql *s) {
    assert(exec(s, "BEGIN"));
    struct page_state m = {.tail = model};
    assert(read_state(s, &m));
    statement stmt = NULL;
    for (uint32_t i = 0; i < 10020; i++) {
        char title[64];
        uint8_t data[256];
        snprintf(title, sizeof title, "Journey %u", i);
        uint32_t size = trip(data, title, i == 12 ? "岸 Sunset 50%_" : "Bring a warm jacket", i % 2);
        assert(store_record(s, &stmt, true, m.layout, ++m.last, i % 6, data, size));
        m.total++;
    }
    assert(finish(s, stmt));
    m.revision++;
    assert(save_state(s, &m, false) && exec(s, "COMMIT"));
    assert(m.last == 10038 && m.total == 10021);
    assert(scalar(s, "SELECT sum(length(payload)) FROM records") > 400000);
    assert(paged_load(s, model) < 100);
    unsigned size = request(m.revision, READ_PAGE, 0, 0, "");
    int bytes = transact(s, size);
    assert(bytes > 0 && bytes < 1024 && *summary(6) == 8 && row(0) == m.last && s->steps < 1000);
    assert(word(summary(2)) == 1671 && word(summary(1) + 4) == 1670);
    in[20] = 1;
    put(in + 16, row(7));
    assert(transact(s, size) > 0 && row(0) == m.last - 8 && row(7) == m.last - 15);
    in[20] = 2;
    put(in + 16, row(0));
    assert(transact(s, size) > 0 && row(0) == m.last - 7 && row(7) == m.last);
    in[20] = 1;
    in[21] = 0;
    put(in + 16, 1100); // Deep seek in the destination index, not an OFFSET scan.
    assert(transact(s, size) > 0 && row(0) == 1099 && row(7) == 1057 && s->steps < 1000);
    size = request(m.revision, READ_PAGE, 0, 0, "岸 sUnSet 50%_");
    assert(transact(s, size) > 0 && word(summary(0) + 8) == 1 && row(0) == m.last);
    in[22] = 1;
    assert(transact(s, size) > 0 && *summary(6) == 1 && row(0) == 31);
    in[21] = 2;
    assert(transact(s, size) > 0 && !*summary(6));
    size = request(m.revision, READ_PAGE, 0, 0, "Fuji Sunrise");
    in[22] = 1;
    assert(transact(s, size) > 0 && *summary(6) == 1 && row(0) == 7);
}

// Connect to the static Rattle probe over two pipes. Both ends use the real
// request and completion formats; only the Android thread handoff is absent.
static void serve(struct sql *s) {
    uint32_t n;
    while (fread(&n, sizeof n, 1, stdin)) {
        assert(n <= JOB_CAP && fread(in, 1, n, stdin) == n);
        int result = transact(s, n);
        n = result > 0 ? (unsigned)result : 1;
        if (result < 0) out[0] = -result;
        assert(fwrite(&n, sizeof n, 1, stdout) && fwrite(out, 1, n, stdout) == n);
        fflush(stdout);
    }
}

static void forma(const char *path, uint32_t count) {
    struct sql s = {0};
    assert(count >= 64 && !(count % 2) && sqlite3_open(path, &s.db) == SQLITE_OK);
    initialize(&s);
    assert(fwrite(&count, 4, 1, stdout) && !fflush(stdout));
    serve(&s);
    assert(scalar(&s, "SELECT count(*) FROM records") == count + 3);
    assert(scalar(&s, "SELECT sum(n) FROM totals") == count + 3);
    assert(paged_load(&s, model) > HEADER && word(model + HEADER) == count + 3);
    assert(word(model + HEADER + 4) == count / 2 - 15 && word(model + HEADER + 8) == 13);
    uint32_t size = request(word(out + 1), READ_PAGE, 0, 0, "");
    put(in + 4, 2);
    in[8] = 1; in[9] = 0; in[11] = 16; in[21] = 0;
    put(in + 16, 48); // Seek through the millionth row from the end.
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    for (int i = 0; i < 100; ++i) {
        assert(transact(&s, size) > 0 && row(0) == 48 && row(15) == 18);
        assert(s.steps < 1200);
    }
    clock_gettime(CLOCK_MONOTONIC, &b);
    fprintf(stderr, "Deep seek: %.1f us/page (100 reads), %d VM steps, SQLite peak heap %lld bytes\n",
        ((b.tv_sec-a.tv_sec)*1e9 + b.tv_nsec-a.tv_nsec)/100000.0, s.steps, (long long)sqlite3_memory_highwater(0));
    // A rejected metadata update must roll back the corresponding row too.
    in[23] = PUT_BOTH;
    put(in + 24, 48);
    put(in + size, 5);
    text(in + size + 4, "x");
    assert(exec(&s, "CREATE TRIGGER fail BEFORE UPDATE ON state BEGIN SELECT RAISE(ABORT,'full'); END"));
    assert(transact(&s, size + 9) == -DB_STORAGE);
    assert(scalar(&s, "SELECT length(payload) FROM records WHERE id=48") > 5);
    assert(exec(&s, "UPDATE records SET payload=X'00' WHERE id=48"));
    in[23] = READ_PAGE;
    put(in + 24, 0);
    assert(transact(&s, size) == -DB_STORAGE);
    assert(sqlite3_close(s.db) == SQLITE_OK);
}

int main(int argc, char **argv) {
    if (argc == 4 && !strcmp(argv[1], "--forma")) {
        forma(argv[2], strtoul(argv[3], NULL, 10));
        return 0;
    }
    bool seed = argc == 3 && !strcmp(argv[1], "--seed");
    bool pipes = argc == 2 && !strcmp(argv[1], "--pipe");
    assert(argc == 1 || seed || pipes);
    fresh_store();
    struct sql s = {0};
    assert(sqlite3_open(seed ? argv[2] : ":memory:", &s.db) == SQLITE_OK);
    initialize(&s);
    migrate_snapshot(&s);
    writes(&s);
    large_collection(&s);
    if (pipes) serve(&s);
    if (!seed && !pipes) {
        uint32_t n = request(5, PUT_METADATA, 0, 0, "");
        in[n++] = 2;
        in[n++] = 0;
        assert(transact(&s, n) > 0 && paged_load(&s, model) == 14 && model[12] == 2);
        assert(exec(&s, "UPDATE records SET payload=X'FF' WHERE id=10038"));
        assert(transact(&s, request(6, READ_PAGE, 0, 0, "")) == -DB_STORAGE);
        assert(exec(&s, "UPDATE state SET tail=X'0000'"));
        assert(paged_load(&s, model) == -1);
    }
    assert(sqlite3_close(s.db) == SQLITE_OK);
    return 0;
}
