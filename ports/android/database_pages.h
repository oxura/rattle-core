// SPDX-License-Identifier: Apache-2.0
// Shared by the Android SQLiteDatabase adapter and the host SQLite probe.
// Everything below runs inside one transaction, including the returned page.
#pragma once

enum { DB_CONFLICT = 1, DB_STORAGE, DB_INVALID, DB_VERSION };
enum { READ_PAGE, PUT_ROW, DELETE_ROW, PUT_METADATA, PUT_BOTH, STAGE_ROWS, PUBLISH_ROWS };
enum { DB_REQUEST = 36, DB_PREFIX = 13, DB_GROUP = 16, DB_METADATA = 8192, DB_ROW = 4096 };

struct request {
    uint32_t version, layout, revision, anchor, id, key, length, size;
    uint8_t buckets, limit, direction, bucket, filter, action;
    const uint8_t *search, *data;
};

static bool parse_request(struct request *q, const uint8_t *data, uint32_t n) {
    if (n < DB_REQUEST || n > JOB_CAP || word(data) != 0xdb030001u) return false;
    *q = (struct request) {
        .version = word(data + 4), .layout = data[8] | data[9] << 8,
        .buckets = data[10], .limit = data[11], .revision = word(data + 12),
        .anchor = word(data + 16), .direction = data[20], .bucket = data[21],
        .filter = data[22], .action = data[23], .id = word(data + 24),
        .key = word(data + 28), .length = word(data + 32), .search = data + DB_REQUEST,
    };
    if (data[8] > 16 || data[9] > 1 || !q->buckets || q->buckets > 64 || !q->limit || q->limit > 64 ||
        q->direction > 2 || (q->bucket != 255 && q->bucket >= q->buckets) || q->filter > 1 ||
        q->length > 512 || q->length > n - DB_REQUEST || q->action > PUBLISH_ROWS) return false;
    q->data = q->search + q->length;
    q->size = n - DB_REQUEST - q->length;
    if (q->action && !q->revision) return false;
    if (q->action == PUT_ROW) return q->size <= DB_ROW && q->key < q->buckets;
    if (q->action == PUT_BOTH) {
        if (q->key >= q->buckets || q->size < 4) return false;
        uint32_t row = word(q->data);
        return row <= DB_ROW && row <= q->size - 4 && q->size - 4 - row <= DB_METADATA;
    }
    if (q->action == STAGE_ROWS)
        return q->key && q->key <= 64 && q->id <= UINT32_MAX - q->key;
    if (q->key) return false;
    if (q->action == PUBLISH_ROWS) return q->size <= DB_METADATA;
    if (q->action == DELETE_ROW) return q->id && !q->size;
    return !q->id && q->size <= DB_METADATA;
}

struct page_state {
    uint32_t version, last, total, revision, layout, size;
    uint8_t *tail;
};

static uint32_t state_crc(const struct page_state *m) {
    uint8_t fields[20];
    put(fields, m->version);
    put(fields + 4, m->last);
    put(fields + 8, m->total);
    put(fields + 12, m->revision);
    put(fields + 16, m->layout);
    return crc32(crc32(0, fields, sizeof fields), m->tail, m->size);
}

static bool read_state(struct sql *s, struct page_state *m) {
    statement c = query(s, "SELECT version,last_id,row_count,revision,layout,checksum,"
        "CASE WHEN length(tail)<=8192 THEN tail END FROM state WHERE slot=1 AND "
        "EXISTS(SELECT 1 FROM sqlite_master WHERE type='index' AND name='records_by_bucket' AND tbl_name='records') "
        "AND (SELECT count(*) FROM sqlite_master WHERE type='trigger' AND tbl_name='records' "
        "AND name IN ('records_added','records_removed','records_changed'))=3");
    if (!c) return false;
    uint32_t checksum;
    int n;
    bool ok = next(s, c) == 1 && number(s, c, 0, &m->version) && number(s, c, 1, &m->last) &&
        number(s, c, 2, &m->total) && m->total <= m->last && number(s, c, 3, &m->revision) && m->revision &&
        number(s, c, 4, &m->layout) && number(s, c, 5, &checksum) && (n = blob(s, c, 6, m->tail, DB_METADATA)) >= 0;
    if (ok) {
        m->size = n;
        ok = checksum == state_crc(m);
    }
    return finish(s, c) && ok;
}

// A cold launch restores the ordinary model version and opaque tail. The
// first page is fetched on the worker, not reconstructed on the UI thread.
static int paged_load(struct sql *s, uint8_t *model) {
    struct page_state m = {.tail = model + HEADER};
    if (!read_state(s, &m)) return -1;
    put(model, m.version);
    put(model + 4, m.last);
    put(model + 8, RECORDS);
    return HEADER + m.size;
}

static bool save_state(struct sql *s, const struct page_state *m, bool create) {
    const char *sql = create ?
        "INSERT INTO state(slot,version,last_id,row_count,revision,layout,checksum,tail) VALUES(1,?,?,?,?,?,?,?)" :
        "UPDATE state SET version=?,last_id=?,row_count=?,revision=?,layout=?,checksum=?,tail=? WHERE slot=1";
    uint32_t args[] = {m->version, m->last, m->total, m->revision, m->layout, state_crc(m)};
    statement stmt = NULL;
    bool ok = change(s, &stmt, sql, args, 6, m->tail, m->size);
    return finish(s, stmt) && ok;
}

static uint32_t record_crc(uint32_t id, uint32_t bucket, const uint8_t *data, uint32_t size) {
    uint8_t key[8];
    put(key, id);
    put(key + 4, bucket);
    return crc32(crc32(0, key, sizeof key), data, size);
}

// The projection is defined by the app's row layout: N leading Writer::text
// values, an opaque middle and an optional final boolean. Keep a separate
// literal-search projection so SQLite never decodes arbitrary payload bytes.
enum destination { UPDATE_EXISTING, INSERT_NEW, INSERT_STAGED };
static bool store_record(struct sql *s, statement *stmt, enum destination dest, uint32_t layout,
                         uint32_t id, uint32_t bucket, const uint8_t *data, uint32_t size) {
    uint8_t search[DB_ROW];
    uint32_t n = 0, at = 0, end = size, flag = 0;
    if (size > DB_ROW) return false;
    if (layout & 256) {
        if (!size || (flag = data[--end]) > 1) return false;
    }
    for (uint32_t i = 0; i < (layout & 255); i++) {
        if (end - at < 4) return false;
        uint32_t len = word(data + at);
        at += 4;
        if (len > end - at) return false;
        if (i) search[n++] = 255; // Not a UTF-8 byte: a match cannot span fields.
        memcpy(search + n, data + at, len);
        at += len;
        n += len;
    }
    const char *sql = dest == INSERT_STAGED ?
        "INSERT INTO pending(id,bucket,flagged,checksum,payload,search) VALUES(?,?,?,?,?,CAST(lower(CAST(? AS TEXT)) AS BLOB))" :
        dest == INSERT_NEW ?
        "INSERT INTO records(id,bucket,flagged,checksum,payload,search) VALUES(?,?,?,?,?,CAST(lower(CAST(? AS TEXT)) AS BLOB))" :
        "UPDATE records SET flagged=?3,checksum=?4,payload=?5,search=CAST(lower(CAST(?6 AS TEXT)) AS BLOB) "
        "WHERE id=?1 AND bucket=?2";
    uint32_t args[] = {id, bucket, flag, record_crc(id, bucket, data, size)};
    return mutate(s, stmt, sql, args, 4, data, size, search, n);
}

// The old snapshot was already validated by read_model. Build the projection
// once and keep totals incrementally thereafter. No count scan per page.
static bool migrate(struct sql *s, const struct request *q, struct page_state *m,
                    const uint8_t *old, uint32_t size) {
    if (!exec(s, "ALTER TABLE state ADD COLUMN revision INTEGER NOT NULL DEFAULT 1") ||
        !exec(s, "ALTER TABLE state ADD COLUMN layout INTEGER NOT NULL DEFAULT 0") ||
        !exec(s, "ALTER TABLE records ADD COLUMN flagged INTEGER NOT NULL DEFAULT 0") ||
        !exec(s, "ALTER TABLE records ADD COLUMN checksum INTEGER NOT NULL DEFAULT 0") ||
        !exec(s, "ALTER TABLE records ADD COLUMN search BLOB NOT NULL DEFAULT X''") ||
        !exec(s, "CREATE TABLE totals(bucket INTEGER PRIMARY KEY,n INTEGER NOT NULL,flags INTEGER NOT NULL,"
                 "CHECK(n>=0 AND flags BETWEEN 0 AND n))")) return false;
    m->version = q->version;
    m->layout = q->layout;
    m->revision = 1;
    if (old) {
        m->last = word(old + 4);
        m->total = word(old + 8) & 65535;
        statement stmt = NULL;
        uint32_t at = HEADER;
        bool ok = true;
        for (uint32_t i = 0; i < m->total && ok; i++) {
            const uint8_t *row = old + at;
            uint32_t bucket = word(row + 4), n = row_size(row);
            ok = bucket < q->buckets && store_record(s, &stmt, UPDATE_EXISTING, q->layout,
                                                    word(row), bucket, row + ROW, n - ROW);
            at += n;
        }
        if (!finish(s, stmt) || !ok || size - at > DB_METADATA) return false;
        m->size = size - at;
        memcpy(m->tail, old + at, m->size);
    } else {
        m->size = q->size;
        memcpy(m->tail, q->data, m->size);
    }
    return exec(s, "INSERT INTO totals SELECT bucket,count(*),sum(flagged) FROM records GROUP BY bucket") &&
        exec(s, "CREATE TRIGGER records_added AFTER INSERT ON records BEGIN "
                "INSERT OR IGNORE INTO totals VALUES(NEW.bucket,0,0); "
                "UPDATE totals SET n=n+1,flags=flags+NEW.flagged WHERE bucket=NEW.bucket; END") &&
        exec(s, "CREATE TRIGGER records_removed AFTER DELETE ON records BEGIN "
                "UPDATE totals SET n=n-1,flags=flags-OLD.flagged WHERE bucket=OLD.bucket; END") &&
        exec(s, "CREATE TRIGGER records_changed AFTER UPDATE OF flagged ON records WHEN NEW.flagged<>OLD.flagged BEGIN "
                "UPDATE totals SET flags=flags+NEW.flagged-OLD.flagged WHERE bucket=OLD.bucket; END") &&
        save_state(s, m, !old) && set_version(s, PAGED);
}

// Staging belongs to the revision, not a connection (Android pools handles).
// A new restore replaces an interrupted one only after checking that revision.
static bool staging_at(struct sql *s, uint32_t offset) {
    if (!exec(s, "CREATE TABLE IF NOT EXISTS pending(id INTEGER PRIMARY KEY,bucket INTEGER NOT NULL,"
                 "payload BLOB NOT NULL,flagged INTEGER NOT NULL,checksum INTEGER NOT NULL,search BLOB NOT NULL)"))
        return false;
    if (!offset) return exec(s, "DELETE FROM pending");
    statement c = query(s, "SELECT max(id) FROM pending");
    uint32_t last;
    bool ok = c && next(s, c) == 1 && number(s, c, 0, &last) && last == offset;
    return finish(s, c) && ok;
}

static bool stage_rows(struct sql *s, statement *stmt, const struct request *q) {
    if (!staging_at(s, q->id)) return false;
    const uint8_t *p = q->data;
    uint32_t left = q->size;
    for (uint32_t i = 0; i < q->key; i++) {
        if (left < ROW || word(p) != q->id + i + 1 || word(p + 4) >= q->buckets) return false;
        uint32_t n = row_size(p);
        if (n > left || !store_record(s, stmt, INSERT_STAGED, q->layout, word(p), word(p + 4), p + ROW, n - ROW))
            return false;
        p += n;
        left -= n;
    }
    return !left;
}

static bool apply_change(struct sql *s, const struct request *q, struct page_state *m) {
    if (m->revision == UINT32_MAX) return false;
    statement stmt = NULL;
    bool ok;
    const uint8_t *payload = q->data;
    uint32_t size = q->size;
    if (q->action == PUT_ROW || q->action == PUT_BOTH) {
        uint32_t id = q->id;
        if (!id) {
            if (m->last == UINT32_MAX) return false;
            id = ++m->last;
            m->total++;
        }
        uint32_t n = size;
        if (q->action == PUT_BOTH) { n = word(payload); payload += 4; size -= 4; }
        ok = store_record(s, &stmt, q->id ? UPDATE_EXISTING : INSERT_NEW, m->layout, id, q->key, payload, n);
        payload += n;
        size -= n;
    } else if (q->action == DELETE_ROW) {
        if (!m->total) return false;
        ok = change(s, &stmt, "DELETE FROM records WHERE id=?", &q->id, 1, NULL, 0);
        m->total--;
    } else if (q->action == STAGE_ROWS) {
        ok = !m->last && stage_rows(s, &stmt, q);
    } else if (q->action == PUBLISH_ROWS) {
        ok = !m->last && staging_at(s, q->id) &&
            exec(s, "INSERT INTO records(id,bucket,payload,flagged,checksum,search) "
                    "SELECT id,bucket,payload,flagged,checksum,search FROM pending") &&
            exec(s, "DROP TABLE pending");
        m->last = m->total = q->id;
    } else ok = true;
    if (q->action == PUT_BOTH || q->action == PUT_METADATA || q->action == PUBLISH_ROWS) {
        m->size = size;
        memcpy(m->tail, payload, size);
    }
    m->revision++;
    return finish(s, stmt) && ok && save_state(s, m, false);
}

#define MATCH_SEARCH "instr(search,CAST(lower(?) AS BLOB))>0"

static bool summaries(struct sql *s, const struct request *q, uint8_t *groups, uint32_t total) {
    statement c = query(s, "SELECT bucket,n,flags FROM totals");
    if (!c) return false;
    memset(groups, 0, q->buckets * DB_GROUP);
    int more;
    bool ok = true;
    while ((more = next(s, c)) == 1) {
        uint32_t key, n, flags;
        if (!number(s, c, 0, &key) || key >= q->buckets || !number(s, c, 1, &n) || n > total ||
            !number(s, c, 2, &flags) || flags > n) { ok = false; break; }
        total -= n;
        uint8_t *group = groups + DB_GROUP * key;
        put(group, n);
        put(group + 4, flags);
        if (!q->length) memcpy(group + 8, group, 8);
    }
    if (!finish(s, c) || !ok || more || total) return false;
    if (!q->length) return true;
    c = select_rows(s, "SELECT bucket,count(*),sum(flagged) FROM records WHERE " MATCH_SEARCH " GROUP BY bucket",
                    NULL, 0, q->search, q->length);
    if (!c) return false;
    while ((more = next(s, c)) == 1) {
        uint32_t key, n, flags;
        if (!number(s, c, 0, &key) || key >= q->buckets || !number(s, c, 1, &n) ||
            !number(s, c, 2, &flags) || flags > n) { ok = false; break; }
        uint8_t *group = groups + DB_GROUP * key;
        if (n > word(group) || flags > word(group + 4)) { ok = false; break; }
        put(group + 8, n);
        put(group + 12, flags);
    }
    return finish(s, c) && ok && !more;
}

static int fetch_rows(struct sql *s, const struct request *q, uint32_t last, uint8_t *out, uint32_t at) {
    // Only these constant clauses are combined. Keep the bucket predicate
    // out of the unfiltered query; an OR defeats SQLite's composite seek.
    char sql[256];
    bool bucket = q->bucket != 255, ascending = q->direction == 2;
    uint32_t length = q->filter ? q->length : 0;
    int n = snprintf(sql, sizeof sql, "SELECT id,bucket,checksum,CASE WHEN length(payload)<=4096 THEN payload END "
        "FROM records WHERE id%s?2%s%s ORDER BY id %s LIMIT ?1",
        ascending ? ">" : q->direction ? "<" : "<=", bucket ? " AND bucket=?3" : "",
        length ? " AND " MATCH_SEARCH : "", ascending ? "ASC" : "DESC");
    if (n < 0 || (size_t)n >= sizeof sql) return -DB_INVALID;
    uint32_t args[] = {q->limit, q->anchor, q->bucket};
    statement c = select_rows(s, sql, args, bucket ? 3 : 2, q->search, length);
    if (!c) return -DB_STORAGE;
    uint8_t *count = out + at++;
    *count = 0;
    int more;
    int result = -DB_STORAGE;
    while ((more = next(s, c)) == 1) {
        uint32_t id, key, checksum;
        if (JOB_CAP - at < ROW || !number(s, c, 0, &id) || !id || id > last ||
            !number(s, c, 1, &key) || key >= q->buckets || !number(s, c, 2, &checksum)) goto done;
        uint8_t *row = out + at;
        n = blob(s, c, 3, row + ROW, JOB_CAP - at - ROW);
        if (n < 0 || checksum != record_crc(id, key, row + ROW, n)) goto done;
        put(row, id);
        put(row + 4, key);
        row[8] = n;
        row[9] = n >> 8;
        at += ROW + n;
        ++*count;
    }
    if (!more) result = at;
done:
    return finish(s, c) ? result : -DB_STORAGE;
}

#undef MATCH_SEARCH

static int page_transaction(struct sql *s, const struct request *q, uint8_t *out,
                            int schema_version, const uint8_t *old, uint32_t size) {
    struct page_state m = {.tail = out + DB_PREFIX};
    if (schema_version < PAGED) {
        if (q->revision || q->action) return -DB_CONFLICT;
        if (old && word(old) != q->version) return -DB_VERSION;
        if (!migrate(s, q, &m, old, size)) return -DB_STORAGE;
    } else {
        if (!read_state(s, &m)) return -DB_STORAGE;
        if (m.version != q->version || m.layout != q->layout) return -DB_VERSION;
        if (q->revision && q->revision != m.revision) return -DB_CONFLICT;
        if (q->action && !apply_change(s, q, &m)) return -DB_STORAGE;
    }
    out[0] = 0;
    put(out + 1, m.revision);
    put(out + 5, m.last);
    put(out + 9, m.size);
    uint32_t at = DB_PREFIX + m.size;
    out[at++] = q->buckets;
    if (!summaries(s, q, out + at, m.total)) return -DB_STORAGE;
    return fetch_rows(s, q, m.last, out, at + DB_GROUP * q->buckets);
}
