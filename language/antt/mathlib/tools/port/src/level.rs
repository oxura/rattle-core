// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Level parameters: kinds, items (a constant with a pattern of zeros), and AnTT's levels as text.
use crate::env::*;
use crate::term::{N::*, *};
use crate::util::*;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{LazyLock, OnceLock, RwLock};

/// A generic item is its constant's name; copies are numbered above all names.
pub type ItemId = u32;
/// A set of level parameters of one constant, by position.
pub type Mask = u64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Use {
    pub item: ItemId,
    /// The S-kind parameters that are zero at the use.
    pub pattern: Mask,
    /// The item has a successor where the use has a zero: it is taken at level 0 there, with El p for the type.
    pub uniform: bool,
    pub alevels: String,
}

/// The items that the base has by hand.
static BASE: OnceLock<Map<Name, Vec<Mask>>> = OnceLock::new();
/// Reads base/NAMES.tsv, before any use is resolved.
pub fn load_base(path: &str) {
    let mut m: Map<Name, Vec<Mask>> = Map::default();
    for l in std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}")).lines().skip(1) {
        let w: Vec<&str> = l.split('\t').collect();
        if w.len() < 5 || w[2] != "main" { continue }
        let Some(c) = find(w[0]) else { continue };
        let z = if w[1] == "generic" { 0 } else { w[1].chars().enumerate().fold(0, |z, (k, x)| z | ((x == '0') as Mask) << k) };
        m.entry(c).or_default().push(z);
    }
    for v in m.values_mut() { v.sort_by_key(|z| (std::cmp::Reverse(z.count_ones()), *z)) }
    let _ = BASE.set(m);
}
/// Most zeros first.
fn base_rows(c: Name) -> &'static [Mask] { BASE.get().and_then(|m| m.get(&c)).map_or(&[], |v| &v[..]) }

// Kinds. A level parameter is S-kind if the translation depends on whether it is zero, as in Sort u, which may be Prop.

const KNOWN: u64 = 1 << 63;
static KINDS: OnceLock<Vec<(AtomicU64, AtomicU64)>> = OnceLock::new();

fn bit(ps: &[Name], u: Name) -> Mask { ps.iter().position(|&p| p == u).map_or(0, |i| 1 << i) }
/// The parameters that decide an imax.
fn deciding(cx: &Cx, ps: &[Name], l: L) -> Mask {
    match cx.ln(l) {
        LN::Zero | LN::Param(_) => 0,
        LN::Succ(a) => deciding(cx, ps, a),
        LN::Max(a, b) => deciding(cx, ps, a) | deciding(cx, ps, b),
        LN::IMax(a, b) => if cx.is_zero(b) { 0 } else { deciding(cx, ps, a) | if cx.never_zero(b) { deciding(cx, ps, b) } else { bare(cx, ps, b) } },
    }
}
/// The parameters that must be decided for l - 1 to be written.
fn bare(cx: &Cx, ps: &[Name], l: L) -> Mask {
    // (under no successor, surely under one)
    fn go(cx: &Cx, ps: &[Name], l: L, under: bool) -> (Mask, Mask) {
        match cx.ln(l) {
            LN::Zero => (0, 0),
            LN::Param(u) => if under { (0, bit(ps, u)) } else { (bit(ps, u), 0) },
            LN::Succ(a) => go(cx, ps, a, true),
            LN::IMax(_, b) if cx.is_zero(b) => (0, 0),
            LN::Max(a, b) | LN::IMax(a, b) => {
                let (x, y) = (go(cx, ps, a, under), go(cx, ps, b, under));
                let sure = matches!(cx.ln(l), LN::Max(..)) || cx.never_zero(b);
                (x.0 | y.0, y.1 | if sure { x.1 } else { 0 })
            }
        }
    }
    let (a, b) = go(cx, ps, l, false);
    a & !b | deciding(cx, ps, l)
}
/// The distinct constants with their levels, and the distinct levels of Sorts.
pub fn uses(cx: &mut Cx, e: Raw, ps: &[Name], ls: &[L]) -> (Vec<(Name, Ls)>, Vec<L>) {
    cx.uses(e, ps, ls)
}
fn scan(e: Raw, ps: &[Name], mut have: Mask, block: &[Name]) -> Mask {
    let all = (1 << ps.len()) - 1;
    if have == all { return have }
    let mut later = vec![];
    {
        let mut cx = Cx::default();
        let ls: Vec<L> = ps.iter().map(|&u| cx.lmk(LN::Param(u))).collect();
        let (cs, ss) = uses(&mut cx, e, ps, &ls);
        for l in ss { have |= bare(&cx, ps, l) }
        for (c, ls) in cs {
            if block.contains(&c) { continue }
            for (i, &l) in cx.lss[ls as usize].iter().enumerate() {
                have |= deciding(&cx, ps, l);
                let b = bare(&cx, ps, l);
                if b & !have != 0 { later.push((c, i, b)) }
            }
        }
    }
    for (c, i, b) in later { if b & !have != 0 && kinds(c) >> i & 1 == 1 { have |= b } }
    have
}
fn ind(c: Name) -> &'static Ind { if let Kind::Ind(i) = &decl(c).kind { i } else { crate::fail!("level", "{} is no inductive type", show(c)) } }
/// The types and constructors of c's block.
pub fn block(c: Name) -> Vec<Name> {
    let all = &ind(c).all;
    all.iter().copied().chain(all.iter().flat_map(|&t| ind(t).ctors.iter().copied())).collect()
}
/// (S-kind, S-kind without a theorem's own proof)
pub fn kinds_apart(c: Name) -> (Mask, Mask) {
    let d = decl(c);
    if d.levels.is_empty() { return (0, 0) }
    let cell = &KINDS.get_or_init(|| env().names.iter().map(|_| Default::default()).collect())[c as usize];
    let k = cell.0.load(Relaxed);
    if k & KNOWN != 0 { let s = cell.1.load(Relaxed); if s & KNOWN != 0 { return (k & !KNOWN, s & !KNOWN) } }
    if d.levels.len() > 62 { crate::fail!("level", "{} has too many levels", show(c)) }
    let both = |k| (k, k);
    let r = match &d.kind {
        Kind::Ind(i) if i.all[0] != c => both(kinds(i.all[0])),
        Kind::Ind(_) => { let b = block(c); both(b.iter().fold(0, |h, &m| scan(decl(m).ty, &decl(m).levels, h, &b))) }
        Kind::Ctor { ind, .. } => both(kinds(*ind)),
        Kind::Rec(r) => { let s = d.levels.len() - decl(r.all[0]).levels.len(); both(kinds(r.all[0]) << s | s as Mask) }
        Kind::Axiom | Kind::Quot => both(scan(d.ty, &d.levels, 0, &[])),
        Kind::Def(v, _) | Kind::Opaque(v) => {
            let h = structure_of(c).map_or(0, kinds);
            both(scan(*v, &d.levels, scan(d.ty, &d.levels, h, &[]), &[c]))
        }
        Kind::Thm(v) => {
            let h = scan(d.ty, &d.levels, structure_of(c).map_or(0, kinds), &[]);
            (scan(*v, &d.levels, h, &[]), h)
        }
    };
    cell.1.store(r.1 | KNOWN, Relaxed);
    cell.0.store(r.0 | KNOWN, Relaxed);
    r
}
/// The S-kind parameters.
pub fn kinds(c: Name) -> Mask { kinds_apart(c).0 }
/// The structure of a projection function.
fn structure_of(c: Name) -> Option<Name> {
    let d = decl(c);
    let Kind::Ctor { ind, .. } = decl(d.proj?.ctor).kind else { return None };
    (decl(ind).levels == d.levels).then_some(ind)
}

// Levels as text

/// The greatest of a number and of parameters plus numbers.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Norm { pub k: u32, pub ps: Vec<(Name, u32)> }
pub fn norm(cx: &Cx, l: L) -> Norm {
    fn go(cx: &Cx, l: L, k: u32, r: &mut Norm) {
        match cx.ln(l) {
            LN::Zero => r.k = r.k.max(k),
            LN::Param(u) => match r.ps.iter_mut().find(|p| p.0 == u) { Some(p) => p.1 = p.1.max(k), None => r.ps.push((u, k)) },
            LN::Succ(a) => go(cx, a, k + 1, r),
            LN::IMax(_, b) if cx.is_zero(b) => r.k = r.k.max(k),
            LN::IMax(_, b) if !cx.never_zero(b) => crate::fail!("undecided", "level {}", cx.show_level(l)),
            LN::Max(a, b) | LN::IMax(a, b) => { go(cx, a, k, r); go(cx, b, k, r) }
        }
    }
    let mut r = Norm::default();
    go(cx, l, 0, &mut r);
    r.ps.sort_by_key(|p| show(p.0));
    if r.ps.iter().any(|p| p.1 >= r.k) { r.k = 0 }
    r
}
impl Norm {
    pub fn text(&self) -> String {
        let many = self.ps.len() > 1 || self.k > 0;
        let mut parts: Vec<String> = self.ps.iter().map(|&(u, k)| {
            let u = level_name(u);
            if k == 0 { u } else if many { format!("({u} + {k})") } else { format!("{u} + {k}") }
        }).collect();
        if self.k > 0 || parts.is_empty() { parts.push(self.k.to_string()) }
        parts.join(" ⊔ ")
    }
}
/// A level parameter's name in AnTT. No variable may have it, and none begins with ℓ.
pub fn level_name(u: Name) -> String {
    let s = show(u);
    let good = |c: char| c.is_alphanumeric() || c == '_' || c == '\'' || ('₀'..='₉').contains(&c);
    if s.chars().all(good) { return format!("ℓ{s}") }
    let h = s.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
    let head: String = s.chars().take_while(|&c| good(c)).collect();
    format!("ℓ{head}_{:x}", h & 0xffffff)
}
/// The text of l.
pub fn value(cx: &Cx, l: L) -> String { norm(cx, l).text() }
/// The text of l - 1, for a level that is never zero; "0" for zero (El p is in Type 0).
pub fn alevel(cx: &Cx, l: L) -> String {
    let mut n = norm(cx, l);
    if n.ps.iter().any(|p| p.1 == 0) { crate::fail!("undecided", "level {}", cx.show_level(l)) }
    for p in &mut n.ps { p.1 -= 1 }
    n.k = n.k.saturating_sub(1);
    n.text()
}

// Items

/// A copy's number is a hash of it, so that it doesn't hang on who asks first.
static COPIES: LazyLock<RwLock<(Map<ItemId, (Name, Mask)>, Map<(Name, Mask), ItemId>)>> = LazyLock::new(Default::default);
pub fn item(c: Name, zeros: Mask) -> ItemId {
    if zeros == 0 { return c }
    if let Some(&i) = COPIES.read().unwrap().1.get(&(c, zeros)) { return i }
    let mut g = COPIES.write().unwrap();
    let mut i = (((c as u64) << 32 ^ zeros as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 34) as ItemId | 1 << 30;
    while g.0.get(&i).is_some_and(|&x| x != (c, zeros)) { i += 1 }
    g.0.insert(i, (c, zeros));
    g.1.insert((c, zeros), i);
    i
}
pub fn is_copy(i: ItemId) -> bool { i as usize >= env().names.len() }
pub fn item_mask(i: ItemId) -> (Name, Mask) { if is_copy(i) { COPIES.read().unwrap().0[&i] } else { (i, 0) } }
pub fn item_const(i: ItemId) -> (Name, Vec<bool>) {
    let (c, z) = item_mask(i);
    (c, (0..decl(c).levels.len()).map(|k| z >> k & 1 == 1).collect())
}
/// "" for a generic item, else the parameters that are zero: "@u,v".
pub fn item_suffix(i: ItemId) -> String {
    let (c, z) = item_mask(i);
    if z == 0 { return String::new() }
    let us: Vec<String> = decl(c).levels.iter().enumerate().filter(|p| z >> p.0 & 1 == 1).map(|p| show(*p.1).to_string()).collect();
    format!("@{}", us.join(","))
}
pub fn show_item(i: ItemId) -> String { format!("{}{}", show(item_mask(i).0), item_suffix(i)) }
/// Zero on zeros, one on ones, else the successor of an S-kind parameter, or the parameter.
fn levels_at(cx: &mut Cx, c: Name, zeros: Mask, ones: Mask) -> Vec<L> {
    let s = kinds(c);
    decl(c).levels.iter().enumerate().map(|(k, &u)| {
        let l = if (zeros | ones) >> k & 1 == 1 { cx.lzero() } else { cx.lmk(LN::Param(u)) };
        if zeros >> k & 1 == 0 && s >> k & 1 == 1 { cx.lsucc(l) } else { l }
    }).collect()
}
/// The Lean levels at which an item is translated.
pub fn own_levels(cx: &mut Cx, i: ItemId) -> Vec<L> { let (c, z) = item_mask(i); levels_at(cx, c, z, 0) }
/// The places of c's levels in the order in which AnTT has them: that of the binders, or Lean's if c is written by hand.
pub fn order(c: Name) -> Vec<usize> {
    let d = decl(c);
    let mut r: Vec<usize> = (0..d.levels.len()).collect();
    if r.len() < 2 { return r }
    let home = match &d.kind { Kind::Ind(i) => i.all[0], Kind::Ctor { ind, .. } => self::ind(*ind).all[0], Kind::Rec(x) => x.all[0], _ => structure_of(c).unwrap_or(c) };
    if [c, home].iter().any(|&x| !crate::base::all(x).is_empty() || crate::base::twin(x).is_some()) { return r }
    static KNOWN: LazyLock<Vec<OnceLock<Box<[usize]>>>> = LazyLock::new(|| env().names.iter().map(|_| OnceLock::new()).collect());
    if let Some(r) = KNOWN[c as usize].get() { return r.to_vec() }
    let seen = env().levels_as_read(if let Kind::Rec(_) = d.kind { d.ty } else { decl(home).ty }, &order);
    r.sort_by_key(|&k| seen.iter().position(|&u| u == d.levels[k]).unwrap_or(99 + k));
    let _ = KNOWN[c as usize].set(r.clone().into());
    r
}
/// The names of the item's AnTT level parameters.
pub fn level_params(i: ItemId) -> Vec<String> {
    let (c, z) = item_mask(i);
    order(c).into_iter().filter(|k| z >> k & 1 == 0).map(|k| level_name(decl(c).levels[k])).chain(plain(c).iter().map(|p| level_name(p.1))).collect()
}
/// The parameters of a theorem that are propositions or predicates and stand only as statements. Each is a family of types,
/// at a level of its own that has its name.
pub fn plain(c: Name) -> &'static [(usize, Name)] {
    static KNOWN: LazyLock<Vec<RwLock<Map<Name, &'static [(usize, Name)]>>>> = LazyLock::new(|| (0..64).map(|_| Default::default()).collect());
    let d = decl(c);
    if !matches!(d.kind, Kind::Thm(_) | Kind::Def(..) | Kind::Rec(_)) || d.matcher || d.instance || d.proj.is_some() || crate::sig::is_aux_proof(c) || !crate::base::all(c).is_empty() || show(c).starts_with("Tr") { return &[] }
    if let Some(r) = KNOWN[c as usize % 64].read().unwrap().get(&c) { return r }
    let r: &'static [(usize, Name)] = Vec::leak(aside(|cx| crate::dec_poly::statements(cx, c)));
    KNOWN[c as usize % 64].write().unwrap().insert(c, r);
    r
}
pub fn resolve(cx: &mut Cx, c: Name, ls: Ls) -> Use {
    let ls = cx.ls(ls);
    if ls.is_empty() { return Use { item: c, pattern: 0, uniform: false, alevels: vec!["0"; plain(c).len()].join(", ") } }
    let s = kinds(c);
    let mut p = 0;
    for (k, &l) in ls.iter().enumerate() {
        if s >> k & 1 == 0 { continue }
        if cx.is_zero(l) { p |= 1 << k } else if !cx.never_zero(l) { crate::fail!("undecided", "level {} given to {}", cx.show_level(l), show(c)) }
    }
    let q = kept(cx, c, p);
    let text: Vec<String> = order(c).into_iter().filter(|k| q >> k & 1 == 0).map(|k| if s >> k & 1 == 1 { alevel(cx, ls[k]) } else { value(cx, ls[k]) }).chain(plain(c).iter().map(|_| "0".into())).collect();
    Use { item: item(c, q), pattern: p, uniform: p != q, alevels: text.join(", ") }
}

// Uniformity

/// Runs f on the thread's second Cx: what all threads share is computed there, so that the first goes the same way whoever computes it.
fn aside<R>(f: impl FnOnce(&mut Cx) -> R) -> R {
    thread_local!(static SIDE: std::cell::Cell<Option<Box<Cx>>> = Default::default());
    let mut cx = SIDE.take().filter(|c| c.nodes.len() < 4_000_000).unwrap_or_default();
    cx.side = true;
    cx.begin(0);
    let r = f(&mut cx);
    SIDE.set(Some(cx));
    r
}

static KEPT: LazyLock<Vec<RwLock<Map<(Name, Mask), (Mask, &'static str)>>>> = LazyLock::new(|| (0..64).map(|_| Default::default()).collect());
/// The zeros, among those of the pattern p, that the item for a use at p has: none if c is uniform at p, at most all.
pub fn kept(cx: &mut Cx, c: Name, p: Mask) -> Mask { kept_why(cx, c, p).0 }
/// With the reason why the generic item does not do.
pub fn kept_why(cx: &mut Cx, c: Name, p: Mask) -> (Mask, &'static str) {
    if p == 0 { return (0, "") }
    let d = decl(c);
    let rows = base_rows(c);
    if rows.is_empty() {
        match &d.kind {
            Kind::Ind(i) if i.all[0] != c => return kept_why(cx, i.all[0], p),
            Kind::Ctor { ind, .. } => return kept_why(cx, *ind, p),
            _ => if let Some(t) = structure_of(c) { return kept_why(cx, t, p) }
        }
    }
    let table = &KEPT[(c as usize + p as usize) % 64];
    if let Some(&r) = table.read().unwrap().get(&(c, p)) { return r }
    if !cx.side { return aside(|cx| kept_why(cx, c, p)) }
    let r = if let Some(&z) = rows.iter().find(|&&z| z & !p == 0 && over(cx, c, z, p).is_none()) { (z, "base") } else if let Some(why) = over(cx, c, 0, p) {
        let mut must = 0;
        for k in 0..d.levels.len() {
            if p >> k & 1 == 1 && (p == 1 << k || over(cx, c, p & !(1 << k), p).is_some()) { must |= 1 << k }
        }
        let good = must != p && must != 0 && (must.count_ones() + 1 == p.count_ones() || over(cx, c, must, p).is_none());
        (if good { must } else { p }, why)
    } else { (0, "") };
    *table.write().unwrap().entry((c, p)).or_insert(r)
}
/// Their bodies lift the type of indices by PLift, whose level moves at a Prop; no proof unfolds them there (base/ov/TrOvFinprod.lean).
const ONE_ITEM: [&str; 2] = ["finsum", "finprod"];
/// None if the item of c with the zeros q serves a use at the zeros p, else why not.
fn over(cx: &mut Cx, c: Name, q: Mask, p: Mask) -> Option<&'static str> {
    if q == p { return None }
    let (g, i) = (levels_at(cx, c, q, p & !q), levels_at(cx, c, p, 0));
    let (g, i) = (cx.levels(&g), cx.levels(&i));
    let m = cx.mark();
    let r = attempt(|| {
        let mut w = Walk { cx: &mut *cx, seen: Set::default(), block: vec![], fields: false, why: "" };
        let good = if base_rows(c).contains(&q) || ONE_ITEM.contains(&show(c)) { w.signature(c, g, i, usize::MAX).is_some() } else { w.constant(c, g, i) };
        if good { None } else { Some(w.why) }
    });
    cx.k.trail.truncate(m);
    r.unwrap_or_else(|f| { eprintln!("uniform {}: {} {}", show(c), f.kind, f.msg); Some("failure") })
}

/// One text at two lists of levels: g, the item's with 1 for the parameters in question, and i, the use's.
struct Walk<'a> { cx: &'a mut Cx, seen: Set<(E, E)>, block: Vec<Name>, fields: bool, why: &'static str }
impl Walk<'_> {
    fn no(&mut self, why: &'static str) -> bool { self.why = why; false }
    fn turns(&mut self, g: E, i: E) -> bool { self.cx.is_prop(i) && !self.cx.is_prop(g) }
    fn under(&mut self, g: E, i: E, (a, b): (E, E), (a2, b2): (E, E)) -> (E, E) {
        let l = self.cx.above(&[g, i]);
        let (x, y) = (self.cx.local(l, a, 0), self.cx.local(l, a2, 0));
        (self.cx.inst(b, &[x]), self.cx.inst(b2, &[y]))
    }
    /// The translation of g, with El p for the outer types that turn Prop, converts with that of i.
    fn same(&mut self, g: E, i: E) -> bool {
        if g == i || !self.seen.insert((g, i)) { return true }
        match (self.cx.n(g), self.cx.n(i)) {
            (Sort(l), Sort(k)) => return norm(self.cx, l) == norm(self.cx, k) || self.no("sort"),
            (Pi(a, b), Pi(a2, b2)) => {
                if self.turns(g, i) { return self.no("pi") }
                if !self.same(a, a2) { return false }
                let (b, b2) = self.under(g, i, (a, b), (a2, b2));
                return self.same(b, b2);
            }
            (Local(..), Local(..)) | (LetLocal(..), LetLocal(..)) => return true,
            _ => {}
        }
        if self.cx.is_proof(i) { return true }
        match (self.cx.n(g), self.cx.n(i)) {
            (Const(c, l), Const(_, k)) => {
                if self.block.contains(&c) { return true }
                let (u, v) = (resolve(self.cx, c, l), resolve(self.cx, c, k));
                if u.item != v.item { return self.no("const") }
                u.alevels == v.alevels || self.no("level")
            }
            (App(..), App(..)) => {
                let ((f, xs), (h, ys)) = (self.cx.spine(g), self.cx.spine(i));
                if xs.len() != ys.len() { return self.no("shape") }
                self.same(f, h) && xs.iter().zip(&ys).all(|(&x, &y)| self.same(x, y))
            }
            (Lam(a, b), Lam(a2, b2)) => {
                if !self.same(a, a2) { return false }
                let (b, b2) = self.under(g, i, (a, b), (a2, b2));
                self.same(b, b2)
            }
            (Let(t, v, b), Let(t2, v2, b2)) => {
                if !self.cx.is_prop(t2) && !(self.same(t, t2) && self.same(v, v2)) { return false }
                let l = self.cx.above(&[g, i]);
                let (x, y) = (self.cx.let_local(l, t, v, 0), self.cx.let_local(l, t2, v2, 0));
                let (b, b2) = (self.cx.inst(b, &[x]), self.cx.inst(b2, &[y]));
                self.same(b, b2)
            }
            (Proj(_, _, x), Proj(_, _, y)) => self.same(x, y),
            _ => self.no("shape"),
        }
    }
    /// A type of data that turns Prop: Π into El.
    fn turned(&mut self, g: E, i: E) -> bool {
        let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(g), self.cx.n(i)) else { return self.same(g, i) };
        if !(if self.turns(a, a2) { self.turned(a, a2) } else { self.same(a, a2) }) { return false }
        let (b, b2) = self.under(g, i, (a, b), (a2, b2));
        self.turned(b, b2)
    }
    /// The type of an outer parameter.
    fn outer(&mut self, g: E, i: E) -> bool {
        if g == i { return true }
        let mut t = g;
        while let Pi(_, b) = self.cx.n(t) { t = b }
        if !matches!(self.cx.n(t), Sort(_)) { return if self.turns(g, i) { self.turned(g, i) } else { self.same(g, i) } }
        let (mut g, mut i) = (g, i);
        while let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(g), self.cx.n(i)) {
            if !self.same(a, a2) { return false }
            (g, i) = self.under(g, i, (a, b), (a2, b2));
        }
        let (Sort(l), Sort(k)) = (self.cx.n(g), self.cx.n(i)) else { return self.no("shape") };
        let (l, k) = (norm(self.cx, l), norm(self.cx, k));
        l == k || k == Norm::default() && l == Norm { k: 1, ps: vec![] } || self.no("sort")
    }
    /// The type of c, whose first binders are outer. Gives the locals, and whether the result is a proof at the use.
    fn signature(&mut self, c: Name, g: Ls, i: Ls, outer: usize) -> Option<(Vec<E>, Vec<E>, bool)> {
        let (t, u) = (self.cx.const_type(c, g), self.cx.const_type(c, i));
        let ((xs, r), (ys, s)) = (self.cx.open_pis(t, 1, usize::MAX), self.cx.open_pis(u, 1, usize::MAX));
        for k in 0..xs.len() {
            let (a, b) = (self.cx.local_type(xs[k]), self.cx.local_type(ys[k]));
            if !(if k < outer { self.outer(a, b) } else if self.fields && self.turns(a, b) { self.turned(a, b) } else { self.same(a, b) }) { return None }
        }
        if !self.same(r, s) { if matches!(self.cx.n(r), Sort(_)) { self.why = "result" } return None }
        let proof = self.cx.is_prop(s);
        Some((xs, ys, proof))
    }
    fn constant(&mut self, c: Name, g: Ls, i: Ls) -> bool {
        match &decl(c).kind {
            Kind::Ind(d) => {
                self.block = block(c);
                // A record's field may be a function into proofs as it stands.
                self.fields = d.structure_like() && d.all.len() == 1;
                self.block.clone().iter().all(|&m| self.signature(m, g, i, d.params).is_some())
            }
            Kind::Def(v, _) => {
                let n = aux_arity(self.cx, c);
                let Some((xs, ys, proof)) = self.signature(c, g, i, n) else { return false };
                if proof {
                    let [a, b] = [g, i].map(|l| {
                        let (l, mut r) = (self.cx.ls(l), vec![]);
                        for (k, l) in uses(self.cx, *v, &decl(c).levels, &l).0 {
                            let u = resolve(self.cx, k, l);
                            if kept_why(self.cx, k, u.pattern).1 == "forced" { r.push(u.item) }
                        }
                        r
                    });
                    return b.iter().all(|x| a.contains(x)) || self.no("forced");
                }
                let (v, w) = (self.cx.const_value(c, g).unwrap(), self.cx.const_value(c, i).unwrap());
                let (v, w) = (self.cx.beta(v, &xs), self.cx.beta(w, &ys));
                self.same(v, w)
            }
            Kind::Rec(r) => {
                // A predicate's recursor into data is no plain induction: into Prop it has a copy.
                let (lg, li) = (self.cx.ls(g), self.cx.ls(i));
                if li.len() > decl(r.ind).levels.len() && lg[0] != li[0] && !ind(r.ind).structure_like() {
                    let ls = self.cx.levels(&li[1..]);
                    let mut t = self.cx.const_type(r.ind, ls);
                    while let Pi(_, b) = self.cx.n(t) { t = b }
                    if matches!(self.cx.n(t), Sort(l) if self.cx.is_zero(l)) { return self.no("forced") }
                }
                self.signature(c, g, i, usize::MAX).is_some()
            }
            _ => { let n = aux_arity(self.cx, c); self.signature(c, g, i, n).is_some() }
        }
    }
}
/// How many binders of c's type are parameters: for an auxiliary proof, as many as its parent gives it.
pub fn aux_arity(cx: &mut Cx, c: Name) -> usize {
    let Some((parent, s)) = show(c).rsplit_once('.') else { return usize::MAX };
    if !(s.starts_with("_proof_") || s.starts_with("proof_")) { return usize::MAX }
    let public = || parent.strip_prefix("_private.").and_then(|p| p.split_once(".0.")).and_then(|p| find(p.1));
    let Some(parent) = find(parent).or_else(public) else { return usize::MAX };
    let ls: Vec<L> = decl(parent).levels.iter().map(|&u| cx.lmk(LN::Param(u))).collect();
    let ls = cx.levels(&ls);
    let mut todo = vec![cx.const_type(parent, ls)];
    todo.extend(cx.const_value(parent, ls));
    let (mut seen, mut best) = (Set::default(), usize::MAX);
    while let Some(e) = todo.pop() {
        if !seen.insert(e) { continue }
        if let Lam(..) = cx.n(e) {
            let (mut b, mut n) = (e, 0);
            while let Lam(_, r) = cx.n(b) { b = r; n += 1 }
            let xs = cx.spine(b).1;
            if cx.head_const(b) == Some(c) && xs.len() >= n && (0..n).all(|k| cx.n(xs[xs.len() - 1 - k]) == Var(k as u32)) { best = best.min(xs.len() - n) }
        }
        if cx.head_const(e) == Some(c) {
            let xs = cx.spine(e).1;
            best = best.min(xs.len());
            todo.extend(xs);
        } else { cx.n(e).map(|x, _| { todo.push(x); x }); }
    }
    best
}
