// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The part of the dump that must be fast: it numbers names, writes terms, and puts the declarations in order.
// Dump.lean calls the d_ functions. It reads Lean's objects by their layout in Lean 4.35. The format of the output is in src/env.rs.
#include <lean/lean.h>
// leanc ships no C library headers.
typedef struct FILE FILE;
FILE *fopen(const char *, const char *); size_t fwrite(const void *, size_t, size_t, FILE *); int fclose(FILE *); int fseek(FILE *, long, int); int ferror(FILE *);
void *realloc(void *, size_t); void *calloc(size_t, size_t); void free(void *); void *memcpy(void *, const void *, size_t);
int strcmp(const char *, const char *); int strncmp(const char *, const char *, size_t); void abort(void); int puts(const char *); int fflush(FILE *); int snprintf(char *, size_t, const char *, ...);
typedef uint32_t u32; typedef uint64_t u64; typedef lean_object O;
typedef struct { u32 *p; size_t n, cap; } Vec;
static inline void push(Vec *v, u32 x) { if (v->n == v->cap) { v->cap = v->cap ? v->cap * 2 : 1024; v->p = realloc(v->p, v->cap * 4); } v->p[v->n++] = x; }
static void die(const char *s) { puts(s); fflush(0); abort(); }
#define F(e, i) lean_ctor_get(e, i)
enum { APP, VAR, CONST, SORT, LAM, PI, LET, PROJ, NAT, STR, LZERO, LSUCC, LMAX, LIMAX, LPARAM, LIST };

// Names. For a constant: dep0 to dep1 is its range in deps, module is ~0 until it is written, first and next chain its block,
// and stamp is the last declaration that used it, plus one.
typedef struct { O *o; u32 queued, stamp, dep0, dep1, module, first, next, visited, meta; } Entry;
static Entry *names; static u32 names_n, names_cap, *lookup, lookup_cap;
static inline u64 name_hash(O *n) { return lean_is_scalar(n) ? 1723 : lean_ctor_get_uint64(n, 2 * sizeof(void *)); }
static u32 name(O *n) {
  if (names_n * 2 >= lookup_cap) {
    lookup_cap = lookup_cap ? lookup_cap * 2 : 1 << 16; free(lookup); lookup = calloc(lookup_cap, 4);
    for (u32 i = 0; i < names_n; i++) { u32 h = name_hash(names[i].o) & (lookup_cap - 1); while (lookup[h]) h = (h + 1) & (lookup_cap - 1); lookup[h] = i + 1; }
  }
  u32 h = name_hash(n) & (lookup_cap - 1);
  for (; lookup[h]; h = (h + 1) & (lookup_cap - 1)) if (names[lookup[h] - 1].o == n || lean_name_eq(names[lookup[h] - 1].o, n)) return lookup[h] - 1;
  if (names_n == names_cap) { names_cap = names_cap ? names_cap * 2 : 1 << 16; names = realloc(names, names_cap * sizeof(Entry)); }
  lean_inc(n); names[names_n] = (Entry){.o = n, .first = names_n, .module = ~0u}; lookup[h] = names_n + 1;
  return names_n++;
}
// Whether the last component of the name is s.
static int ends_in(O *n, const char *s) { return lean_obj_tag(n) == 1 && !strcmp(lean_string_cstr(F(n, 1)), s); }
// The name without its macro scopes.
static O *erase_scopes(O *n) {
  O *p = n; while (lean_obj_tag(p) == 2) p = F(p, 0);
  if (!ends_in(p, "_hyg")) return n;
  while (!lean_is_scalar(p) && !ends_in(p, "_@")) p = F(p, 0);
  return lean_is_scalar(p) ? p : F(p, 0);
}
static Vec queue, deps, decls, seg; static size_t queue_head; static u32 current;
// need queues a constant for the dump, and use also makes the current declaration depend on it.
static u32 need(O *n) { u32 i = name(n); if (!names[i].queued) { names[i].queued = 1; push(&queue, i); } return i; }
static u32 use(O *n) { u32 i = need(n); if (names[i].stamp != current + 1) { names[i].stamp = current + 1; push(&deps, i); } return i; }

// Terms. The table has the cell of each object that is already in the segment, by address.
typedef struct { O *k; u32 v; } Slot;
static Slot *memo; static size_t memo_cap, memo_n;
static inline size_t home(O *k) { return (((u64)k >> 3) * 0x9E3779B97F4A7C15ull >> 20) & (memo_cap - 1); }
static inline u32 get(O *k) { for (size_t h = home(k); memo[h].k; h = (h + 1) & (memo_cap - 1)) if (memo[h].k == k) return memo[h].v; return 0; }
static u32 set(O *k, u32 v) {
  if (memo_n * 2 >= memo_cap) {
    Slot *old = memo; size_t oc = memo_cap; memo_cap *= 4; memo = calloc(memo_cap, sizeof(Slot));
    for (size_t i = 0; i < oc; i++) if (old[i].k) { size_t h = home(old[i].k); while (memo[h].k) h = (h + 1) & (memo_cap - 1); memo[h] = old[i]; }
    free(old);
  }
  size_t h = home(k); while (memo[h].k) h = (h + 1) & (memo_cap - 1);
  memo[h].k = k; memo[h].v = v; memo_n++; return v;
}
static inline u32 put(u32 tag, u32 a, u32 b) { if (a >> 28) die("a term is too large for the dump's format"); u32 i = seg.n / 2; push(&seg, tag << 28 | a); push(&seg, b); return i; }
static inline u32 put4(u32 tag, u32 a, u32 b, u32 c, u32 d) { u32 i = put(tag, a, b); push(&seg, c); push(&seg, d); return i; }
static u32 words(u32 tag, u32 n, const u32 *w, size_t k) { u32 i = seg.n / 2; push(&seg, tag << 28 | n); for (size_t j = 0; j < k; j++) push(&seg, w[j]); if (seg.n & 1) push(&seg, 0); return i; }
static u32 level(O *l) {
  // Level zero and the empty list are both box(0), so zero has the key box(1).
  if (lean_is_scalar(l)) { u32 z = get(lean_box(1)); return z ? z : set(lean_box(1), put(LZERO, 0, 0)); }
  u32 r = get(l); if (r) return r;
  switch (lean_obj_tag(l)) {  // the constructors of Lean.Level, by number
  case 1: r = put(LSUCC, level(F(l, 0)), 0); break;
  case 2: case 3: { u32 a = level(F(l, 0)), b = level(F(l, 1)); r = put(lean_obj_tag(l) == 2 ? LMAX : LIMAX, a, b); break; }
  case 4: r = put(LPARAM, name(F(l, 0)), 0); break;
  default: die("a declaration has a level metavariable");
  }
  return set(l, r);
}
static u32 levels(O *ls) {
  u32 r = get(ls); if (r) return r;
  u32 w[256], n = 0;
  for (O *p = ls; !lean_is_scalar(p); p = F(p, 1)) { if (n == 256) die("a constant has more than 256 levels"); w[n++] = level(F(p, 0)); }
  return set(ls, words(LIST, n, w, n));
}
// Whether f is the constant a or b of the root namespace.
static inline int is_const(O *f, const char *a, const char *b) {
  if (lean_ptr_tag(f) != 4) return 0;
  O *n = F(f, 0); return lean_obj_tag(n) == 1 && lean_is_scalar(F(n, 0)) && (ends_in(n, a) || ends_in(n, b));
}
static u64 nodes; static int proof; static O *unit_type, *unit_value;
static u32 term(O *e) {
  u32 r = get(e); if (r) return r;
  switch (lean_ptr_tag(e)) {  // the constructors of Lean.Expr, by number
  case 0: r = put(VAR, lean_unbox(F(e, 0)), 0); break;
  case 3: r = put(SORT, level(F(e, 0)), 0); break;
  case 4: {
    // A theorem may name autoParam unapplied, where simp rewrote under it. To keep meta code out of the dump, Lean.Syntax becomes PUnit
    // and a tactic PUnit.unit, in all theorems and in autoParam itself.
    if (proof) {
      O *n = erase_scopes(F(e, 0));
      if (ends_in(n, "Syntax") && ends_in(F(n, 0), "Lean") && lean_is_scalar(F(F(n, 0), 0))) return set(e, term(unit_type));
      if (lean_obj_tag(n) == 1 && !strncmp(lean_string_cstr(F(n, 1)), "_auto", 5)) return set(e, term(unit_value));
    }
    u32 ls = levels(F(e, 1)); r = put(CONST, use(F(e, 0)), ls); break; }
  case 5: {
    O *f = F(e, 0);
    if (is_const(f, "outParam", "semiOutParam")) return set(e, term(F(e, 1)));
    if (lean_ptr_tag(f) == 5 && is_const(F(f, 0), "optParam", "autoParam")) return set(e, term(F(f, 1)));
    u32 a = term(f), b = term(F(e, 1)); r = put(APP, a, b); break; }
  case 6: case 7: { u32 a = term(F(e, 1)), b = term(F(e, 2));
    r = put4(lean_ptr_tag(e) == 6 ? LAM : PI, a, b, name(erase_scopes(F(e, 0))), lean_ctor_get_uint8(e, 3 * sizeof(void *) + 8)); break; }
  case 8: { u32 a = term(F(e, 1)), b = term(F(e, 2)), c = term(F(e, 3));
    r = put4(LET, a, b, c, name(erase_scopes(F(e, 0))) | (u32)lean_ctor_get_uint8(e, 4 * sizeof(void *) + 8) << 31); break; }
  case 9: { O *l = F(e, 0), *v = F(l, 0);
    if (lean_ptr_tag(l) == 0) {
      Vec d = {0}; lean_inc(v);
      while (!(lean_is_scalar(v) && lean_unbox(v) == 0)) { push(&d, lean_uint32_of_nat(v)); O *w = lean_nat_shiftr(v, lean_box(32)); lean_dec(v); v = w; }
      r = words(NAT, d.n, d.p, d.n); free(d.p);
    } else {
      size_t n = lean_string_size(v) - 1, k = (n + 3) / 4; u32 *w = calloc(k + 1, 4); memcpy(w, lean_string_cstr(v), n);
      r = words(STR, n, w, k); free(w);
    }
    break; }
  case 10: return set(e, term(F(e, 1)));
  case 11: { u32 a = term(F(e, 2)); r = put4(PROJ, a, use(F(e, 0)), lean_unbox(F(e, 1)), 0); break; }
  default: die("a declaration has a free variable or a metavariable");
  }
  nodes++;
  return set(e, r);
}
static FILE *out; static u64 cells;
O *d_open(O *path, O *t, O *v) { unit_type = t; unit_value = v; out = fopen(lean_string_cstr(path), "wb"); if (!out) die("can't open the output file"); u64 z[4] = {0}; fwrite(z, 8, 4, out); cells = 4; name(lean_box(0)); return lean_box(0); }
u32 d_term(O *e) {
  free(memo); memo_cap = 256; memo_n = 0; memo = calloc(memo_cap, sizeof(Slot)); seg.n = 0; push(&seg, 0); push(&seg, 0);
  u32 r = term(e); seg.p[0] = r; seg.p[1] = seg.n / 2;
  fwrite(seg.p, 4, seg.n, out); u64 at = cells; cells += seg.n / 2; if (cells >> 32) die("the dump is too large for its format");
  return at;
}
u32 d_name(O *n) { return name(n); }
u32 d_need(O *n) { return need(n); }
O *d_next(O *unit) { if (queue_head == queue.n) return lean_box(0); O *n = names[queue.p[queue_head++]].o; lean_inc(n); return n; }
O *d_begin(O *n, u32 module, O *first, uint8_t is_proof) { proof = is_proof; current = name(n); u32 r = name(first); names[current].module = module; names[current].first = r; names[current].dep0 = names[current].dep1 = deps.n; return lean_box(0); }
O *d_end(O *unit) { names[current].dep1 = deps.n; return lean_box(0); }
O *d_link(O *a, O *b) { u32 i = name(a), j = name(b); names[i].next = j; return lean_box(0); }
O *d_word(u32 x) { push(&decls, x); return lean_box(0); }
// Whether the constant has been written.
uint8_t d_has(O *n) {
  for (u32 h = name_hash(n) & (lookup_cap - 1); lookup[h]; h = (h + 1) & (lookup_cap - 1)) if (lean_name_eq(names[lookup[h] - 1].o, n)) return names[lookup[h] - 1].module != ~0u;
  return 0;
}
u64 d_nodes(O *unit) { return nodes; }

// The order: each block after what it uses.
static Vec order; static u32 late;
static void visit(u32 i) {
  i = names[i].first; if (names[i].visited) return;
  names[i].visited = 1;
  for (u32 m = i; m; m = names[m].next) for (u32 k = names[m].dep0; k < names[m].dep1; k++) { u32 d = deps.p[k]; if (names[d].module > names[i].module) late++; visit(d); names[i].meta |= names[names[d].first].meta; }
  for (u32 m = i; m; m = names[m].next) push(&order, m);
}
// Puts the constant in the order, and tells whether it uses meta code.
uint8_t d_visit(O *n) { u32 i = name(n); visit(i); return names[names[i].first].meta; }
O *d_meta(O *unit) { names[names[current].first].meta = 1; return lean_box(0); }
static char *text; static size_t text_n, text_cap;
static void append(const char *s, size_t n) { if (text_n + n > text_cap) { text_cap = (text_n + n) * 2; text = realloc(text, text_cap); } memcpy(text + text_n, s, n); text_n += n; }
static void show(O *n) {
  if (lean_is_scalar(n)) return;
  if (!lean_is_scalar(F(n, 0))) { show(F(n, 0)); append(".", 1); }
  if (lean_ptr_tag(n) == 2) { char b[32]; append(b, snprintf(b, 32, "%zu", lean_unbox(F(n, 1)))); return; }
  const char *s = lean_string_cstr(F(n, 1)); size_t k = lean_string_size(F(n, 1)) - 1;
  int q = k == 0 || (s[0] >= '0' && s[0] <= '9'); for (size_t i = 0; i < k; i++) q |= s[i] == '.';
  if (q) append("«", 2); append(s, k); if (q) append("»", 2);
}
O *d_show(O *n) { text_n = 0; show(n); return lean_mk_string_from_bytes(text, text_n); }
// The header is written last, so a dump that was cut short has no magic number.
u32 d_close(O *unit) {
  u64 h[4] = {0x31504d55444e4c, cells, 0, 0};
  if (decls.n & 1) push(&decls, 0);
  fwrite(decls.p, 4, decls.n, out); h[2] = h[1] + decls.n / 2;
  Vec o = {0}; push(&o, order.n); for (size_t i = 0; i < order.n; i++) push(&o, order.p[i]);
  if (o.n & 1) push(&o, 0);
  fwrite(o.p, 4, o.n, out); h[3] = h[2] + o.n / 2;
  text_n = 0; o.n = 0; push(&o, names_n); for (u32 i = 0; i < names_n; i++) { show(names[i].o); push(&o, text_n); }
  fwrite(o.p, 4, o.n, out); fwrite(text, 1, text_n, out);
  if (fflush(out) || ferror(out) || fseek(out, 0, 0) || fwrite(h, 8, 4, out) != 4 || fclose(out)) die("can't write the output file");
  return late;
}
