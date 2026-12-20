// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The decompiler's rules for eliminations and introductions. See dec.rs: tr.site(e, "rule") before the work, tr.mark(key, answer) after it.
use crate::env::*;
use crate::level;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::rc::Rc;
use std::sync::LazyLock;

#[derive(Default)]
pub struct Memo { pub missing: Option<Set<V>>, /// What the left side binds, if the proof may have helpers; and these
    pub scope: Option<Vec<E>>, pub helpers: Vec<(V, A, A)>, /// The slot of the item's own proof, with its telescope
    pub top: Option<(String, std::sync::Arc<Sig>, Vec<E>)>, /// The elims on a type with no index and no function into itself
    simple_types: Set<A>,  /// Hoisted proofs, decompiled last
    pub later: Vec<(String, E, E, Sh, Vec<V>)>, simple: Map<E, E>, plans: Map<(Name, Ls, bool), Option<Rc<crate::dec_poly::Plan>>> }
impl Memo { pub fn plans(&mut self) -> &mut Map<(Name, Ls, bool), Option<Rc<crate::dec_poly::Plan>>> { &mut self.plans } }

#[derive(Clone, Copy, PartialEq)]
pub enum R { Cases, RecOn, Rec, Inline, Twin(usize), Dite, ByCases, AndI, IffI, ExI, OrI(bool), TrueI, NoNat, NoConf, Aux, Mk, Brec, /** over types (level::plain) */ Plain }
const INLINE: &str = "Exists.elim Or.elim Or.elim3 And.elim Iff.elim Nonempty.elim False.elim absurd Not.elim Nat.recAux Nat.casesAuxOn inferInstance inferInstanceAs \
    Or.intro_left Or.intro_right Function.comp flip Subtype.prop Subtype.coe_prop ExistsUnique.intro Or.by_cases Nat.rec' Function.swap Not.intro And.comm Or.comm Iff.comm \
    Exists.imp' Lean.injEq_helper forall_not_of_not_exists imp_intro not_and_of_not_left not_and_of_not_right Function.mt Nonempty.map PEmpty.elim Empty.elim Sum.elim Function.const";
static RULES: LazyLock<Map<Name, R>> = LazyLock::new(|| {
    let mut m = Map::default();
    let mut put = |s: &str, r| if let Some(c) = find(s) { m.insert(c, r); };
    for s in INLINE.split_whitespace() { put(s, R::Inline) }
    for (i, t) in crate::dec_poly::TWINS.iter().enumerate() { for s in t.0.split(' ') { put(s, R::Twin(i)) } }
    for (s, r) in [("dite", R::Dite), ("Classical.byCases", R::ByCases), ("by_cases", R::ByCases), ("Decidable.byCases", R::ByCases), ("And.intro", R::AndI), ("Iff.intro", R::IffI),
        ("Exists.intro", R::ExI), ("Or.inl", R::OrI(true)), ("Or.inr", R::OrI(false)), ("True.intro", R::TrueI), ("trivial", R::TrueI), ("noConfusion_of_Nat", R::NoNat)] { put(s, r) }
    m
});
pub fn rule(c: Name) -> Option<R> {
    if let Some(&r) = RULES.get(&c) { if !matches!(r, R::Twin(_)) || level::plain(c).is_empty() { return Some(r) } }
    let d = decl(c);
    if d.matcher { return Some(R::Inline) }
    if let Kind::Rec(_) = d.kind { return Some(R::Rec) }
    if let Kind::Ctor { ind, .. } = d.kind { return matches!(&decl(ind).kind, Kind::Ind(i) if i.structure_like()).then_some(R::Mk) }
    let s = show(c);
    let last = s.rsplit('.').next().unwrap();
    if d.aux_rec && last == "casesOn" { return Some(R::Cases) }
    if d.aux_rec && last == "recOn" { return Some(R::RecOn) }
    if last == "brecOn" { return Some(R::Brec) }
    if last.starts_with("_sparseCasesOn") { return Some(R::Inline) }
    if last == "noConfusion" { return Some(R::NoConf) }
    if is_aux_proof(c) { return Some(R::Aux) }
    (!level::plain(c).is_empty()).then_some(R::Plain)
}
pub fn ind(c: Name) -> Option<&'static Ind> { if let Kind::Ind(i) = &decl(c).kind { Some(i) } else { None } }
pub fn g(t: &mut Tr, s: &str) -> A { t.l.o.global(s, "") }
/// f {x = a} …
pub fn imps(t: &mut Tr, f: &str, xs: &[(&str, A)]) -> A { let mut r = g(t, f); for &(n, x) in xs { r = t.l.o.named(r, Mode::Implicit, n, x) } r }
fn inst(t: &mut Tr, f: A, n: &str, x: A) -> A { t.l.o.named(f, Mode::Inst, n, x) }
pub fn mentions(t: &Tr, e: E, xs: &[E]) -> bool {
    let Some(low) = xs.iter().map(|&x| t.cx.level(x)).min() else { return false };
    let (mut todo, mut seen) = (vec![e], Set::default());
    while let Some(e) = todo.pop() {
        if t.cx.level(e) < low || !seen.insert(e) { continue }
        if xs.contains(&e) { return true }
        match t.cx.n(e) { Local(_, a, _) | LetLocal(_, a, _) => todo.push(a), n => { n.map(|x, _| { todo.push(x); x }); } }
    }
    false
}
/// The bound variable k stands in e.
fn loose_has(t: &Tr, e: E, k: u32) -> bool {
    if t.cx.loose(e) <= k { return false }
    if let Var(j) = t.cx.n(e) { return j == k }
    if t.cx.loose(e) == k + 1 { return true }
    if let Some(&r) = t.cx.has.borrow().get(&(e, k)) { return r }
    deep();
    let mut r = false;
    t.cx.n(e).map(|x, d| { r = r || loose_has(t, x, k + d); x });
    t.cx.has.borrow_mut().insert((e, k), r);
    r
}
fn bare(t: &Tr, mut a: A) -> A { while let AN::Mark(_, x) = t.l.o.n(a) { a = x } a }
fn is_global(t: &Tr, a: A, s: &str) -> bool { matches!(t.l.o.n(a), AN::Global(x, _) if t.l.o.text(x) == s) }
fn head_a(t: &Tr, mut a: A) -> A { loop { match t.l.o.n(a) { AN::App(f, _) | AN::Named(f, ..) | AN::Mark(_, f) => a = f, _ => return a } } }
fn free(t: &Tr, a: A, v: V) -> bool { t.l.o.depth(a) >= t.l.o.vars[v as usize].depth && t.l.o.variables(&[a]).contains(&v) }
/// The slot takes every code that a names.
pub fn codes_ok(t: &mut Tr, a: A) -> bool {
    if t.l.dec.elim.missing.is_none() {
        let s = t.sig(t.l.item);
        let m = t.l.vars.iter().filter(|(k, _)| k.1 && s.takes.get(t.cx.level(k.0) as usize - 1) == Some(&false) && t.cx.tag(k.0) == UNBUNDLED).map(|x| *x.1).collect();
        t.l.dec.elim.missing = Some(m);
    }
    let m = t.l.dec.elim.missing.as_ref().unwrap();
    m.is_empty() || t.l.o.variables(&[a]).is_disjoint(m)
}
/// λ xs. b, with the names of the locals.
pub fn lams(t: &mut Tr, xs: &[E], b: E) -> E {
    let r = t.cx.bind(Lam, xs, b);
    let mut y = r;
    for x in xs { if let Some(&n) = t.l.hints.get(x) { t.cx.binder.entry(y).or_insert((n, Bi::Explicit)); } let Lam(_, b) = t.cx.n(y) else { break }; y = b }
    r
}

/// The explicit steps between El and the forms, as their short twins.
pub fn short(t: &mut Tr, name: &str, l: &str, xs: &[A]) -> Option<A> {
    let id = |t: &Tr, mut f: A, n: usize| { for _ in 1..n { let AN::Lam(_, b) = t.l.o.n(f) else { return false }; f = b } matches!(t.l.o.n(f), AN::Lam(v, b) if t.l.o.n(b) == AN::Var(v)) };
    let call = |t: &mut Tr, f: &str, l: &str, ns: &[&str], rest: &[A]| { let mut r = t.l.o.global(f, l); for (n, &x) in ns.iter().zip(xs) { r = t.l.o.named(r, Mode::Implicit, n, x) } t.l.o.apps(r, rest) };
    let first = l.split(',').next().unwrap_or("");
    Some(match name {
        "∀ᵖ_elim" => call(t, "◌⬝◌", l, &["α", "p"], &xs[2..]),
        "∀ᵖ_intro" => all_in(t, l, xs).unwrap_or_else(|| call(t, "in_all", l, &["α", "p"], &xs[2..])),
        "≡ᵖ_intro" if is_global(t, head_a(t, xs[3]), "refl") => call(t, "in_refl", l, &["A", "a"], &[]),
        "≡ᵖ_intro" => call(t, "in_eq", l, &["A", "a", "b"], &xs[3..]),
        "≡ᵖ_elim" => {
            let f = call(t, "out_eq", l, &["A"], &[]);
            let f = inst(t, f, "c", xs[1]);
            let f = t.l.o.named(f, Mode::Implicit, "a", xs[2]);
            let f = t.l.o.named(f, Mode::Implicit, "b", xs[3]);
            t.l.o.app(f, xs[4])
        }
        "∧ᵖ_intro" => call(t, "in_and", "", &["p", "q"], &xs[2..]),
        "↔ᵖ_intro" => call(t, "in_iff", "", &["p", "q"], &xs[2..]),
        "∧ᵖ_left" | "∧ᵖ_right" => call(t, if name.ends_with("left") { "◌⬝₀" } else { "◌⬝₁" }, "", &["p", "q"], &xs[2..]),
        "↔ᵖ_mp" | "↔ᵖ_mpr" => { let h = call(t, if name.starts_with('∧') { "out_and" } else { "out_iff" }, "", &["p", "q"], &xs[2..]); t.l.o.proj(h, if name.ends_with("left") || name.ends_with("mp") { "0" } else { "1" }) }
        "¬ᵖ_intro" => call(t, "in_not", "", &["p"], &xs[1..]),
        "¬ᵖ_elim" => call(t, "out_not", "", &["p"], &xs[1..]),
        "⊥ᵖ_elim" => call(t, "out_false", "", &[], xs),
        "⊥ᵖ_intro" => call(t, "in_false", "", &[], xs),
        "⊤ᵖ_intro" => g(t, "in_true"),
        "∃ᵖ_intro" | "∃ᵖ_elim" if id(t, xs[3], 2) => call(t, if name == "∃ᵖ_intro" { "in_exists" } else { "out_ex" }, first, &["α", "p"], &xs[4..]),
        "∨ᵖ_intro" | "∨ᵖ_elim" if id(t, xs[4], 1) && id(t, xs[5], 1) => call(t, if name == "∨ᵖ_intro" { "in_or" } else { "out_or" }, "", &["p", "q"], &xs[6..]),
        _ => return None,
    })
}
/// The steps of Base.Exact.Short and Lean's names for std's lemmas, by the names that a reader knows.
fn plainer(t: &mut Tr, a: A) -> Option<A> {
    let spine = |t: &Tr, mut h: A| { let mut xs = vec![]; while let AN::App(f, x) | AN::Named(f, _, _, x) = t.l.o.n(h) { xs.push(x); h = f } xs.reverse(); if let AN::Global(g, l) = t.l.o.n(h) { Some((t.l.o.text(g).to_string(), t.l.o.text(l).to_string(), xs)) } else { None } };
    if let AN::Ann(u, e) = t.l.o.n(a) {
        let AN::Unfold(k, e) = t.l.o.n(e) else { return None };
        let (g, _, xs) = spine(t, e)?;
        let by = match (g.as_str(), xs.len()) {
            ("ex-con", 2) => { let h = t.l.o.call("∃_imp", "", &[xs[1], xs[0]]); Some(t.l.o.call("in_exists", "", &[h])) }
            ("ex-out-con", 2) => { let h = t.l.o.call("out_ex", "", &xs[..1]); Some(t.l.o.call("∃_imp", "", &[xs[1], h])) }
            ("or-con", 3) => { let h = t.l.o.call("∨_imp", "", &[xs[1], xs[2], xs[0]]); Some(t.l.o.call("in_or", "", &[h])) }
            ("or-out-con", 3) => { let h = t.l.o.call("out_or", "", &xs[..1]); Some(t.l.o.call("∨_imp", "", &[xs[1], xs[2], h])) }
            ("inl-con" | "inr-con", 1) => Some(t.l.o.call(if g == "inl-con" { "or_inl" } else { "or_inr" }, "", &xs)),
            _ => None,
        };
        if let Some(r) = by { let r = t.l.o.mk(AN::Unfold(k, r)); return Some(t.l.o.mk(AN::Ann(u, r))) }
        let AN::App(_, code) = t.l.o.n(u) else { return None };
        let (_, l, ys) = spine(t, code)?;
        let to = match (g.as_str(), xs.len(), ys.len()) { ("all-con", 1, 2) => "∀ᵖ_intro", ("eq-con", 1, 3) => "≡ᵖ_intro", ("and-con", 2, 2) => "∧ᵖ_intro", ("iff-con", 2, 2) => "↔ᵖ_intro", ("not-con", 1, 1) => "¬ᵖ_intro",
            ("ex-in-con", 2, 2) => return Some(t.at("in_ex", &l, &[("{α", ys[0]), ("{p", ys[1]), ("", xs[0]), ("", xs[1])])),
            ("or-l-con" | "or-r-con", 1, 2) => return Some(t.at(if g == "or-l-con" { "in_left" } else { "in_right" }, "", &[("{p", ys[0]), ("{q", ys[1]), ("", xs[0])])),
            _ => return None };
        return short(t, to, &l, &[ys, xs].concat());
    }
    let (g, l, x) = spine(t, a)?;
    Some(match (g.as_str(), x.len()) {
        ("all-at", 1) => t.l.o.call("out_all", "", &x),
        ("not-at", 1) => t.l.o.call("out_not", "", &x),
        ("and-fst" | "and-snd", 1) => t.l.o.call(if g == "and-fst" { "◌⬝₀" } else { "◌⬝₁" }, "", &x),
        ("iff-fst" | "iff-snd", 1) => { let h = t.l.o.call("out_iff", "", &x); t.l.o.proj(h, if g == "iff-fst" { "0" } else { "1" }) }
        ("eq-out", 2) => t.at("out_eq", "", &[("⦃c", x[1]), ("", x[0])]),
        ("out_all", 2) if l.is_empty() => t.l.o.call("◌⬝◌", "", &x),
        ("Eq-trans", 6) => t.at("◌∙◌", &l, &[("{A", x[0]), ("{a", x[1]), ("{b", x[2]), ("{c", x[3]), ("", x[4]), ("", x[5])]),
        ("congr_arg", 6) => t.at("ap", &l, &[("{A", x[0]), ("{B", x[1]), ("", x[4]), ("{x", x[2]), ("{y", x[3]), ("", x[5])]),
        ("Eq-symm", 4) => t.at("sym", &l, &[("{A", x[0]), ("{a", x[1]), ("{b", x[2]), ("", x[3])]),
        ("Eq-refl" | "rfl", 2) => t.at("refl", &l, &[("{A", x[0]), ("{a", x[1])]),
        ("funext", 5) => t.at("fun_ext", &l, &[("{A", x[0]), ("{B", x[1]), ("{f", x[2]), ("{g", x[3]), ("", x[4])]),
        ("Or-inl" | "Or-inr", 3) => { let (p, q) = (t.l.o.call("El", "", &x[..1]), t.l.o.call("El", "", &x[1..2])); t.at(if g == "Or-inl" { "or_inl" } else { "or_inr" }, "0, 0", &[("{A", p), ("{B", q), ("", x[2])]) }
        ("⊤ᵖ_intro", 0) => g_in_true(t),
        _ => return None,
    })
}
fn g_in_true(t: &mut Tr) -> A { g(t, "in_true") }
/// The same for the steps that a slot's data holds.
pub fn shorten(t: &mut Tr, s: &mut Slot) {
    fn go(t: &mut Tr, a: A, seen: &mut Map<A, A>) -> A {
        if a == NONE { return a }
        if let Some(&r) = seen.get(&a) { return r }
        deep();
        let (n, mut xs) = (t.l.o.n(a), vec![]);
        t.l.o.parts(n, |x| xs.push(x));
        for x in xs { go(t, x, seen); }
        let m = t.l.o.map(n, &mut |_, x| seen[&x]);
        let mut r = if m == n { a } else { t.l.o.mk(m) };
        let (mut h, mut xs) = (r, vec![]);
        while let AN::App(f, x) = t.l.o.n(h) { xs.push(x); h = f }
        xs.reverse();
        if let AN::Global(g, l) = t.l.o.n(h) {
            let (g, l) = (t.l.o.text(g).to_string(), t.l.o.text(l).to_string());
            let n = match g.as_str() { "⊥ᵖ_intro" | "⊥ᵖ_elim" => 1, "¬ᵖ_intro" | "¬ᵖ_elim" => 2, "∀ᵖ_intro" | "∧ᵖ_left" | "∧ᵖ_right" | "↔ᵖ_mp" | "↔ᵖ_mpr" => 3,
                "∀ᵖ_elim" | "≡ᵖ_intro" | "∧ᵖ_intro" | "↔ᵖ_intro" => 4, "≡ᵖ_elim" | "∃ᵖ_intro" | "∃ᵖ_elim" => 5, "∨ᵖ_intro" | "∨ᵖ_elim" => 7, _ => usize::MAX };
            if n == xs.len() {
                if g == "≡ᵖ_intro" && matches!(t.l.o.n(xs[3]), AN::Lam(_, b) if b == xs[1] || b == xs[2]) { xs[3] = t.l.o.global("refl", "") }
                if let Some(u) = short(t, &g, &l, &xs) { r = u }
            }
        }
        if let Some(u) = plainer(t, r) { r = u }
        seen.insert(a, r);
        r
    }
    let mut r = s.clone();
    if attempt(|| {
        let seen = &mut Map::default();
        for b in &mut r.binders { b.ty = go(t, b.ty, seen) }
        r.result = go(t, r.result, seen);
        if let Body::Term(b) = &mut r.body { *b = go(t, *b, seen) }
    }).is_ok() { *s = r }
}
/// in_all λ a. in_all λ b. … as in_all₂ λ a b. …
fn all_in(t: &mut Tr, l: &str, xs: &[A]) -> Option<A> {
    let AN::Lam(v, b) = t.l.o.n(xs[2]) else { return None };
    let AN::App(mut f, body) = t.l.o.n(b) else { return None };
    let (mut ys, AN::Lam(..)) = (vec![], t.l.o.n(body)) else { return None };
    while let AN::Named(h, _, _, y) = t.l.o.n(f) { ys.push(t.l.o.lam(v, y)); f = h }
    let AN::Global(n, ls) = t.l.o.n(f) else { return None };
    if !t.l.o.text(n).starts_with("in_all") || ys.len() > 6 { return None }
    let (k, ls) = (ys.len(), format!("{l}, {}", t.l.o.text(ls)));
    ys.push(xs[0]);
    let mut r = t.l.o.global(["in_all₂", "in_all₃", "in_all₄", "in_all₅", "in_all₆"][k - 2], &ls);
    for (i, &y) in ys.iter().rev().enumerate() { r = t.l.o.named(r, Mode::Implicit, if i == k { "p" } else { ["α", "β", "γ", "δ", "ε", "ζ"][i] }, y) }
    let body = t.l.o.lam(v, body);
    Some(t.l.o.app(r, body))
}
/// The level of form_ty s p, as a sort.
pub fn form_sort(t: &mut Tr, s: Sh, p: E) -> L { let z = t.cx.lzero(); t.form_sort(s, p).unwrap_or_else(|| t.cx.lsucc(z)) }
/// The instance of Mere for the form s of p.
pub fn mere(t: &mut Tr, s: Sh, p: E) -> Option<A> {
    let (s, p) = t.not_as_pi(s, p);
    let sh = t.shape(s);
    let p = if matches!(sh, Shape::El | Shape::Rec) { p } else { t.view(p) };
    let xs = t.cx.spine(p).1;
    let pi = |t: &mut Tr, a: A, v: V, c: Sh, b: E| { let (f, m) = (t.form_ty(c, b), mere(t, c, b)?); let (f, m) = (t.l.o.lam(v, f), t.l.o.lam(v, m)); Some(t.at("Π_mere", "", &[("{α", a), ("{P", f), ("⦃a", m)])) };
    Some(match sh {
        Shape::El => { let c = t.val(p); t.at("El-mere", "", &[("{p", c)]) }
        Shape::True => g(t, "Unit-mere"),
        Shape::False => g(t, "⊥_mere"),
        Shape::Ex(_) => { let f = t.form_ty(s, p); let AN::App(_, a) = t.l.o.n(f) else { unreachable!() }; t.at("∥∥₁_mere", "", &[("{A", a)]) }
        Shape::Or(a, b) => { let r = [t.form_ty(a, xs[0]), t.form_ty(b, xs[1])]; let a = t.l.o.call("◌⊎◌", "", &r); t.at("∥∥₁_mere", "", &[("{A", a)]) }
        Shape::Path => { let (c, (l, a, x, y)) = (t.code(xs[0]), t.ends(&xs)); if !codes_ok(t, c) { return None } t.at("≡_mere", &l, &[("{A", a), ("{a", x), ("{b", y), ("⦃c", c)]) }
        Shape::And(a, b) => { let r = [("{P", t.form_ty(a, xs[0])), ("{Q", t.form_ty(b, xs[1])), ("⦃a", mere(t, a, xs[0])?), ("⦃b", mere(t, b, xs[1])?)]; t.at("×_mere", "", &r) }
        Shape::Iff(a, b) => {
            let (u, w, v) = (t.form_ty(a, xs[0]), t.form_ty(b, xs[1]), t.l.o.blank());
            let r = [("{P", t.l.o.mk(AN::Pi(Mode::Explicit, v, u, w))), ("{Q", t.l.o.mk(AN::Pi(Mode::Explicit, v, w, u))), ("⦃a", pi(t, u, v, b, xs[1])?), ("⦃b", pi(t, w, v, a, xs[0])?)];
            t.at("×_mere", "", &r)
        }
        Shape::Pi(d, c) => {
            let Pi(a, b) = t.cx.n(p) else { unreachable!() };
            let x = t.fresh(p, a, d.map_or(DATA, proof_tag), &[p]);
            let (b, v, ta) = (t.cx.inst(b, &[x]), t.v(x, false), match d { Some(d) => t.form_ty(d, a), None => t.ty(a) });
            pi(t, ta, v, c, b)?
        }
        Shape::Rec => t.form_inst(p, "mere"),
        Shape::Var => { let m = t.plain_at(p, true); if !codes_ok(t, m) { return None } m }
        Shape::Not(_) => unreachable!(),
    })
}
/// The inside of a record of one field that was just made.
fn unwrapped(t: &Tr, a: A) -> Option<A> {
    match t.l.o.n(bare(t, a)) {
        AN::Ann(_, r) => unwrapped(t, r),
        AN::Record(_, xs) => { let xs = &t.l.o.lists[xs as usize]; (xs.len() == 1).then(|| xs[0]) }
        AN::App(f, x) if is_global(t, head_a(t, f), DEC) => Some(x),
        _ => None,
    }
}
const DEC: &str = "dec";
const CC: &str = "c$g only ($,)";
/// No look-up finds the code of an iff.
fn has_iff(t: &mut Tr, s: Sh) -> bool {
    match t.shape(s) {
        Shape::Iff(..) | Shape::Var => true,
        Shape::Pi(d, c) => d.is_some_and(|d| has_iff(t, d)) || has_iff(t, c),
        Shape::And(a, b) | Shape::Or(a, b) => has_iff(t, a) || has_iff(t, b),
        Shape::Not(a) | Shape::Ex(a) => has_iff(t, a),
        _ => false,
    }
}
fn iff(t: &mut Tr, name: &'static str, x: A, s: Sh, p: E) -> Option<A> {
    let Shape::Iff(a, b) = t.shape(s) else { return None };
    if has_iff(t, a) || has_iff(t, b) { return None }
    let (k, xs) = (t.site(p, name)?, t.cx.spine(p).1);
    let r = t.by_enc2(name, a, xs[0], b, xs[1], &[x]).filter(|&r| codes_ok(t, r))?;
    Some(t.mark(k, r))
}
fn flat(sh: Shape) -> bool { match sh { Shape::Pi(d, c) => d.unwrap_or(EL) == EL && c == EL, Shape::And(a, b) | Shape::Iff(a, b) | Shape::Or(a, b) => a == EL && b == EL, Shape::Not(a) | Shape::Ex(a) => a == EL, _ => false } }
/// One call between the shape s and El.
fn one_call(t: &mut Tr, x: A, s: Sh, p: E, enc: bool) -> Option<A> { across(t, x, s, p, enc).or_else(|| flat(t.shape(s)).then(|| t.across(x, s, p, enc))) }
/// At the head of Tr::across.
pub fn across(t: &mut Tr, x: A, s: Sh, p0: E, enc: bool) -> Option<A> {
    let sh = t.shape(s);
    let p0 = if sh == Shape::Rec { t.unalias(p0) } else { p0 };
    if sh == Shape::Rec && t.cx.head_const(p0).is_none() { crate::fail!("dec", "no record") }
    let one = |t: &Tr| !matches!(ind(t.cx.head_const(p0).unwrap()), Some(i) if i.structure_like());
    let flat = flat(sh);
    if enc {
        match (sh, t.l.o.n(bare(t, x))) {
            (Shape::El | Shape::True | Shape::False | Shape::Path, _) => return None,
            (Shape::Rec, _) if one(t) => return unwrapped(t, x),
            (Shape::And(a, b), AN::Tuple(l)) => {
                let (l, xs) = (t.l.o.lists[l as usize].clone(), t.cx.spine(p0).1);
                let r = [t.val(xs[0]), t.val(xs[1]), t.to_el(l[0], a, xs[0]), t.to_el(l[1], b, xs[1])];
                return Some(t.base("∧ᵖ_intro", "", &r));
            }
            (Shape::Pi(..) | Shape::Not(_) | Shape::Or(..) | Shape::Ex(_), _) if flat => return None,
            _ => {}
        }
        if !t.l.o.inferable(x) { return None }
        if has_iff(t, s) { return iff(t, "enc_iff", x, s, p0) }
        let k = t.site(p0, "enc")?;
        let r = t.enc_term(x, s, p0).filter(|&r| codes_ok(t, r))?;
        return Some(t.mark(k, r));
    }
    if matches!(sh, Shape::El | Shape::True | Shape::False) { return None }
    if flat {
        let p = t.view(p0);
        let xs = t.cx.spine(p).1;
        match sh {
            Shape::Pi(..) => {
                let h = head_a(t, x);
                if is_global(t, h, "enc") { if let Some(r) = t.dec_term(x, s, p0).filter(|&r| codes_ok(t, r)) { return Some(r) } }
                let Pi(a, b) = t.cx.n(p) else { unreachable!() };
                let tag = t.first_tag(a);
                let y = t.fresh(p, a, tag, &[p]);
                let b = t.cx.inst(b, &[y]);
                let (l, ta, vb, v) = (t.alev(a), t.ty(a), t.val(b), t.v(y, false));
                let (vb, f) = (t.l.o.lam(v, vb), t.l.o.global("out_all", &l));
                let f = t.l.o.named(f, Mode::Implicit, "α", ta);
                let f = t.l.o.named(f, Mode::Implicit, "p", vb);
                return Some(t.l.o.app(f, x));
            }
            Shape::And(..) | Shape::Iff(..) => {
                let (u, v) = (t.val(xs[0]), t.val(xs[1]));
                let f = imps(t, if let Shape::And(..) = sh { "out_and" } else { "out_iff" }, &[("p", u), ("q", v)]);
                return Some(t.l.o.app(f, x));
            }
            _ => return None,
        }
    }
    if has_iff(t, s) { return iff(t, "dec_iff", x, s, p0) }
    let k = t.site(p0, "dec")?;
    let r = t.dec_term(x, s, p0).filter(|&r| codes_ok(t, r))?;
    Some(t.mark(k, r))
}
/// The two forms are one type, with ¬ a for a → ⊥.
fn alike(t: &mut Tr, s: Sh, p: E, s2: Sh, p2: E) -> bool {
    let ((s, p), (s2, p2)) = (t.not_as_pi(s, p), t.not_as_pi(s2, p2));
    if s == s2 { return t.same_form(s, p, p2) }
    let (xs, ys) = (t.cx.spine(p).1, t.cx.spine(p2).1);
    match (t.shape(s), t.shape(s2)) {
        (Shape::Pi(d, c), Shape::Pi(d2, c2)) => {
            let (Pi(a, b), Pi(a2, b2)) = (t.cx.n(p), t.cx.n(p2)) else { return false };
            if !match (d, d2) { (Some(d), Some(d2)) => alike(t, d, a, d2, a2), (None, None) => t.soft(a, a2), _ => false } { return false }
            let x = t.fresh(p, a, d.map_or(DATA, proof_tag), &[p, p2]);
            let (b, b2) = (t.cx.inst(b, &[x]), t.cx.inst(b2, &[x]));
            alike(t, c, b, c2, b2)
        }
        (Shape::And(a, b), Shape::And(c, d)) | (Shape::Iff(a, b), Shape::Iff(c, d)) | (Shape::Or(a, b), Shape::Or(c, d)) => alike(t, a, xs[0], c, ys[0]) && alike(t, b, xs[1], d, ys[1]),
        _ => false,
    }
}
/// The pass that decides which Mere a theorem takes; it uses only the rules that the library's signatures were made with.
fn settled(t: &Tr) -> bool { t.l.dec.sure && t.open.is_none() }
pub fn coerce(t: &mut Tr, x: A, s: Sh, p: E, s2: Sh, p2: E) -> Option<A> {
    let m = t.cx.mark();
    if !settled(t) && alike(t, s, p, s2, p2) { return Some(x) }
    t.cx.drop_to(m);
    let mut through;
    match (t.shape(s), t.shape(s2)) {
        (Shape::Rec, Shape::Rec) => { let (q, q2) = (t.view(p), t.view(p2)); ((q, q2) != (p, p2) && t.same_form(s, q, q2)).then_some(x) }
        (Shape::Iff(..), Shape::Iff(..)) | (Shape::And(..), Shape::And(..)) | (Shape::Ex(_), Shape::Ex(_)) | (Shape::Or(..), Shape::Or(..)) | (Shape::Pi(..), Shape::Pi(..))
            if t.l.o.inferable(x) && !matches!(t.l.o.n(bare(t, x)), AN::Ann(..)) && t.site(p2, "through").is_some() && { through = (|| { let h = one_call(t, x, s, p, true)?; if !t.soft(p, p2) { return None } one_call(t, h, s2, p2, false) })().filter(|&r| !matches!(t.shape(s), Shape::Pi(..)) || !crate::rec::names(&t.l.o, r, &["Π_proof_encodes"])); through.is_some() } => through,
        (Shape::Iff(..), Shape::Iff(..)) | (Shape::And(..), Shape::And(..)) if !t.l.dec.sure && t.l.o.inferable(x) && matches!(t.l.o.n(bare(t, x)), AN::App(..) | AN::Named(..)) => {
            let h = t.fresh_over(u32::MAX, p, proof_tag(s), &[p, p2], x);
            let (v, y, any) = (t.v(h, false), t.var(h, false), g(t, "_"));
            let r = t.coerce(y, s, p, s2, p2);
            Some(t.l.o.mk(AN::Let(v, any, x, r)))
        }
        (Shape::Ex(a), Shape::Ex(b)) => {
            let (xs, ys) = (t.cx.spine(p).1, t.cx.spine(p2).1);
            if !t.soft(xs[0], ys[0]) { return None }
            let tag = t.first_tag(xs[0]);
            let y = t.fresh(ys[1], xs[0], tag, &[p, p2]);
            let (q, q2, v) = (t.cx.beta(xs[1], &[y]), t.cx.beta(ys[1], &[y]), t.v(y, false));
            let f = t.over(a, q, &[p, p2, y], None, |t, h| t.coerce(h, a, q, b, q2));
            let fs = [f, t.form_ty(a, q), t.form_ty(b, q2)].map(|f| t.l.o.lam(v, f));
            let ty = t.ty(xs[0]);
            let h = imps(t, "∃_imp", &[("α", ty), ("p", fs[1]), ("q", fs[2])]);
            Some(t.l.o.apps(h, &[fs[0], x]))
        }
        (Shape::Or(a, b), Shape::Or(c, d)) => {
            let (xs, ys) = (t.cx.spine(p).1, t.cx.spine(p2).1);
            let [f, h] = [(a, c, 0), (b, d, 1)].map(|(a, c, i)| t.over(a, xs[i], &[p, p2], None, |t, h| t.coerce(h, a, xs[i], c, ys[i])));
            let ts = [t.form_ty(a, xs[0]), t.form_ty(c, ys[0]), t.form_ty(b, xs[1]), t.form_ty(d, ys[1])];
            let k = imps(t, "∨_imp", &[("a", ts[0]), ("c", ts[1]), ("b", ts[2]), ("d", ts[3])]);
            Some(t.l.o.apps(k, &[f, h, x]))
        }
        _ => None,
    }
}

/// An eliminator at its arguments.
#[derive(Clone)]
pub struct Cases { c: Name, ls: Ls, how: R, pub ind: Name, pub ps: Vec<E>, pub motive: E, pub idx: Vec<E>, pub major: E, pub minors: Vec<E>, pub extra: Vec<E> }
impl Cases {
    pub fn of(t: &mut Tr, c: Name, ls: Ls, how: R, xs: &[E]) -> Option<Cases> {
        let i = match &decl(c).kind { Kind::Rec(r) => { if r.motives != 1 { return None } r.ind } _ => find(show(c).rsplit_once('.')?.0)? };
        let d = ind(i)?;
        if how == R::RecOn && (d.all.len() != 1 || d.nested > 0) { return None }
        let (p, n, k) = (d.params, d.indices, d.ctors.len());
        if xs.len() < p + 2 + n + k { return None }
        let (idx, minors) = if how == R::Rec { (p + 1 + k, p + 1) } else { (p + 1, p + 2 + n) };
        let motive = t.cx.head_beta(xs[p]);
        Some(Cases { c, ls, how, ind: i, ps: xs[..p].to_vec(), motive, idx: xs[idx..idx + n].to_vec(), major: xs[idx + n], minors: xs[minors..minors + k].to_vec(), extra: xs[p + 2 + n + k..].to_vec() })
    }
    pub fn term(&self, t: &mut Tr) -> E {
        let f = t.cx.mk(Const(self.c, self.ls));
        let m = [&self.idx[..], &[self.major]].concat();
        let xs = if self.how == R::Rec { [&self.ps[..], &[self.motive], &self.minors, &m, &self.extra].concat() } else { [&self.ps[..], &[self.motive], &m, &self.minors, &self.extra].concat() };
        t.cx.apps(f, &xs)
    }
    fn fields(&self, k: usize) -> usize { let Kind::Ctor { fields, .. } = decl(ind(self.ind).unwrap().ctors[k]).kind else { unreachable!() }; fields }
    pub fn inductive(&self) -> bool { self.how != R::Cases && ind(self.ind).unwrap().recursive }
    fn levels(&self, t: &mut Tr) -> Ls { let l = t.cx.ls(self.ls); t.cx.levels(&l[l.len() - decl(self.ind).levels.len()..]) }
    pub fn major_type(&self, t: &mut Tr) -> E { let l = self.levels(t); let f = t.cx.mk(Const(self.ind, l)); t.cx.apps(f, &[&self.ps[..], &self.idx].concat()) }
    /// The motive's body, if it names none of its variables.
    fn constant(&self, t: &mut Tr) -> Option<E> {
        let mut b = self.motive;
        for _ in 0..=self.idx.len() { let Lam(_, r) = t.cx.n(b) else { return None }; b = r }
        (t.cx.loose(b) == 0).then_some(b)
    }
}
fn under(t: &Tr, mut e: E, n: usize) -> Option<E> { for _ in 0..n { let Lam(_, b) = t.cx.n(e) else { return None }; e = b } Some(e) }
/// The binder at depth n of e goes; its variable is not used. make: Lam for the first 'lams', then Pi if pi.
fn drop_binder(t: &mut Tr, e: E, n: usize) -> E {
    let (Lam(a, b) | Pi(a, b)) = t.cx.n(e) else { unreachable!() };
    if n == 0 { return lower(t, b, 0) }
    let b = drop_binder(t, b, n - 1);
    t.cx.remk(e, if let Lam(..) = t.cx.n(e) { Lam(a, b) } else { Pi(a, b) })
}
fn lower(t: &mut Tr, e: E, d: u32) -> E {
    if t.cx.loose(e) <= d { return e }
    if let Some(&r) = t.cx.lowered.get(&(e, d)) { return r }
    let m = match t.cx.n(e) { Var(k) => Var(k - 1), n => n.map(|x, k| lower(t, x, d + k)) };
    let r = t.cx.remk(e, m);
    t.cx.lowered.insert((e, d), r);
    r
}
/// Hypotheses that were moved into the motive, and that nothing uses, go. minors: each with the number of its fields.
fn prune(t: &mut Tr, motive: &mut E, bound: usize, minors: &mut [(E, usize)], extra: &mut Vec<E>) -> bool {
    let mut changed = false;
    for j in (0..extra.len()).rev() {
        let Some(m) = drop_pi(t, *motive, bound, j) else { continue };
        let Some(ms) = minors.iter().map(|&(m, n)| drop_arg(t, m, n + j)).collect::<Option<Vec<E>>>() else { continue };
        *motive = m;
        for (m, x) in minors.iter_mut().zip(ms) { m.0 = x }
        extra.remove(j);
        changed = true;
    }
    changed
}
/// The family m of so many variables, without its premise k.
fn drop_pi(t: &mut Tr, m: E, bound: usize, k: usize) -> Option<E> {
    let mut b = under(t, m, bound)?;
    for _ in 0..k { let Pi(_, r) = t.cx.n(b) else { return None }; b = r }
    let Pi(_, r) = t.cx.n(b) else { return None };
    (!loose_has(t, r, 0)).then(|| drop_binder(t, m, bound + k))
}
/// The proof e without its argument j, which goes unused through casts and case analyses.
fn drop_arg(t: &mut Tr, e: E, j: usize) -> Option<E> {
    match t.cx.n(e) {
        Lam(_, b) if j == 0 => return (!loose_has(t, b, 0)).then(|| lower(t, b, 0)),
        Lam(a, b) => { let b = drop_arg(t, b, j - 1)?; return Some(t.cx.remk(e, Lam(a, b))) }
        Let(a, v, b) => { let b = drop_arg(t, b, j)?; return Some(t.cx.remk(e, Let(a, v, b))) }
        _ => {}
    }
    deep();
    let (f, mut xs) = t.cx.spine(e);
    let Const(c, ls) = t.cx.n(f) else { return None };
    if show(c) == "Eq.ndrec" && xs.len() >= 6 {
        let k = xs.len() - 6 + j;
        xs[2] = drop_pi(t, xs[2], 1, k)?;
        xs[3] = drop_arg(t, xs[3], k)?;
        return Some(t.cx.apps(f, &xs));
    }
    let r = rule(c);
    if let Some(how @ (R::Cases | R::Rec | R::RecOn)) = r {
        let mut cs = Cases::of(t, c, ls, how, &xs)?;
        if cs.inductive() { return None }
        let k = cs.extra.len() + j;
        cs.motive = drop_pi(t, cs.motive, cs.idx.len() + 1, k)?;
        for i in 0..cs.minors.len() { cs.minors[i] = drop_arg(t, cs.minors[i], cs.fields(i) + k)? }
        return Some(cs.term(t));
    }
    // the result type is a parameter; the types of later parameters may name it only as their result
    let (mut ty, mut doms) = (t.cx.const_type(c, ls), vec![]);
    while let Pi(a, b) = t.cx.n(ty) { doms.push(a); ty = b }
    let n = doms.len();
    if xs.len() < n { return None }
    let p = if let Var(v) = t.cx.n(ty) { n - 1 - v as usize } else if r == Some(R::NoConf) && xs.len() == n {
        let ys = t.cx.spine(ty).1;
        let heads: Vec<Option<Name>> = ys.iter().rev().filter_map(|&y| if let Var(v) = t.cx.n(y) { Some(t.cx.head_const(xs[n - 1 - v as usize]).filter(|&k| matches!(decl(k).kind, Kind::Ctor { .. }))) } else { None }).collect();
        let cons: Vec<Name> = heads.into_iter().flatten().collect();
        if cons.len() != 2 || cons[0] == cons[1] { return None }
        (0..n).find(|&i| matches!(t.cx.n(doms[i]), Sort(_)) && show(env().binders(decl(c).ty)[i].0) == "P")?
    } else { return None };
    let k = xs.len() - n + j;
    xs[p] = drop_pi(t, xs[p], 0, k)?;
    for i in p + 1..n {
        let v = (i - 1 - p) as u32;
        if !loose_has(t, doms[i], v) { continue }
        let (mut a, mut m) = (doms[i], 0);
        while let Pi(d, b) = t.cx.n(a) { if loose_has(t, d, v + m) { return None } a = b; m += 1 }
        if t.cx.n(a) != Var(v + m) { return None }
        xs[i] = drop_arg(t, xs[i], m as usize + k)?;
    }
    Some(t.cx.apps(f, &xs))
}
fn is_refl(t: &Tr, e: E) -> bool { t.cx.is(e, "Eq.refl") || t.cx.is(e, "rfl") }
/// T.casesOn (fun x' => x = x' → G) x (fun fields h => Eq.ndrec m h.symm …) rfl, as the case analysis with the motive of the casts.
fn direct(t: &mut Tr, c: &Cases) -> Option<Cases> {
    if !c.idx.is_empty() || c.inductive() { return None }
    let ms: Vec<(E, usize)> = c.minors.iter().enumerate().map(|(k, &m)| (m, c.fields(k))).collect();
    let (motive, minors, extra) = uncast(t, c.major, &ms, &c.extra)?;
    Some(Cases { motive, minors, extra, ..c.clone() })
}
fn uncast(t: &mut Tr, major: E, minors: &[(E, usize)], extra: &[E]) -> Option<(E, Vec<E>, Vec<E>)> {
    if !is_refl(t, *extra.first()?) || !matches!(t.cx.n(major), Local(..)) { return None }
    let (mut common, mut r): (Option<(E, Vec<E>)>, Vec<E>) = (None, vec![]);
    for &(m, n) in minors {
        let b = under(t, m, n + 1)?;
        let (f, xs) = t.cx.spine(b);
        if !t.cx.is(f, "Eq.ndrec") || xs.len() < 6 || xs[4] != major || loose_has(t, xs[3], 0) || t.cx.loose(xs[2]) > 0 || xs[6..].iter().any(|&x| t.cx.loose(x) > 0) { return None }
        let here = (xs[2], xs[6..].to_vec());
        if common.get_or_insert(here.clone()) != &here { return None }
        let mut nodes = vec![m];
        for _ in 0..n { let Lam(_, b) = t.cx.n(*nodes.last().unwrap()) else { unreachable!() }; nodes.push(b) }
        let mut b = lower(t, xs[3], 0);
        for &y in nodes[..n].iter().rev() { let Lam(a, _) = t.cx.n(y) else { unreachable!() }; b = t.cx.remk(y, Lam(a, b)) }
        r.push(b);
    }
    let (m, more) = common?;
    Some((m, r, [&more[..], &extra[1..]].concat()))
}
/// The same for a lemma that is a case analysis, as WithTop.recTopCoe.
fn direct_lemma(t: &mut Tr, c: Name, ls: Ls, xs: &[E]) -> Option<E> {
    let n = env().binders(decl(c).ty).len();
    if xs.len() <= n || !is_refl(t, xs[n]) { return None }
    let (mut ty, mut doms) = (t.cx.const_type(c, ls), vec![]);
    while let Pi(a, b) = t.cx.n(ty) { doms.push(a); ty = b }
    let App(f, x) = t.cx.n(ty) else { return None };
    let (Var(m), Var(x)) = (t.cx.n(f), t.cx.n(x)) else { return None };
    let (m, x) = (n - 1 - m as usize, n - 1 - x as usize);
    let mut at = vec![];
    for i in m + 1..n {
        let v = (i - 1 - m) as u32;
        if !loose_has(t, doms[i], v) { continue }
        let (mut a, mut k) = (doms[i], 0);
        while let Pi(d, b) = t.cx.n(a) { if loose_has(t, d, v + k) { return None } a = b; k += 1 }
        if t.cx.n(t.cx.head(a)) != Var(v + k) { return None }
        at.push((i, k as usize));
    }
    let ms: Vec<(E, usize)> = at.iter().map(|&(i, k)| (xs[i], k)).collect();
    let (motive, minors, extra) = uncast(t, xs[x], &ms, &xs[n..])?;
    let mut ys = xs[..n].to_vec();
    ys[m] = motive;
    for (&(i, _), y) in at.iter().zip(minors) { ys[i] = y }
    let f = t.cx.mk(Const(c, ls));
    Some(t.cx.apps(f, &[ys, extra].concat()))
}
/// A local for the next binder of a minor premise; the name is the premise's, else the node's.
pub fn field(t: &mut Tr, minor: &mut E, node: E, ty: E, tag: u32, es: &mut Vec<E>) -> E {
    let named = if let Lam(_, b) = t.cx.n(*minor) { std::mem::replace(minor, b) } else { node };
    let x = t.fresh(named, ty, tag, es);
    es.push(x);
    x
}
/// let (a, b) = h in body
fn split(t: &mut Tr, h: A, xs: &[E], body: A) -> A {
    let vs: Vec<V> = xs.iter().map(|&x| t.v(x, false)).collect();
    let inferred = t.l.o.inferable(body);
    let b = t.l.o.lams(&vs, body);
    t.l.o.raw(if inferred { "isplit $, $.." } else { "csplit $, $.." }, &[h, b])
}
/// What follows from the equation h : q between constructors. Those of a sealed ℤ are no constructors to cc.
fn apart(t: &mut Tr, h: A, q: E) -> A {
    let ty = t.cx.spine(q).1[0];
    if env().shut_rec.is_some_and(|c| crate::base::row(c, "linear").is_some()) && t.cx.quiet(|c| { let w = c.whnf(ty); c.is(w, "Int") }) { let xs = [g(t, "omega"), g(t, "Int-linear"), h]; return t.l.o.raw("c$g only ($g, $,)", &xs) }
    let f = g(t, "cc");
    t.l.o.raw(CC, &[f, h])
}
fn typed(t: &mut Tr, h: A, s: Sh, p: E) -> A { t.named_term(h, s, p, |_, h| h) }
/// The proof e in a shape that 'want' accepts, else in the shape 'or' at w.
fn scrutinee(t: &mut Tr, e: E, w: E, want: fn(Shape) -> bool, or: Shape) -> (A, Sh, E) {
    let Some((h, s, p)) = attempt(|| t.infer(e)).map_err(|f| if matches!(f.kind, "deep" | "steps" | "too-large" | "hard-data") { std::panic::resume_unwind(Box::new(f)) }).ok().filter(|x| t.has_shape(x.1, x.2)) else {
        let deep = t.shape_of(w, Style::Native, false);
        let h = t.check(e, w, deep);
        return (typed(t, h, deep, w), deep, w);
    };
    if want(t.shape(s)) { return (h, s, t.view(p)) }
    if let Some(r) = unfold_at(t, h, s, p, want) { return r }
    let deep = t.shape_of(w, Style::Native, false);
    let s2 = match t.shape(deep) { Shape::Ex(b) if matches!(t.shape(b), Shape::And(..) | Shape::Ex(..)) && !has_iff(t, b) && t.enc_inst(deep, w).is_some_and(|i| codes_ok(t, i)) && t.site(w, "dec").is_some() => deep, _ => t.sh(or) };
    let h = t.coerce(h, s, p, s2, w);
    (typed(t, h, s2, w), s2, w)
}
fn cases(t: &mut Tr, e: E, mut c: Cases, p: E, s: Sh) -> Option<A> {
    let (mut changed, k) = (false, t.known.clone());
    if let Some(d) = direct(t, &c) { c = d; changed = true }
    if let Some(b) = iota(t, &c) { return Some(t.check(b, p, s)) }
    if !c.inductive() {
        changed |= inward(t, &mut c);
        let mut ms: Vec<(E, usize)> = c.minors.iter().enumerate().map(|(i, &m)| (m, c.fields(i))).collect();
        changed |= prune(t, &mut c.motive, c.idx.len() + 1, &mut ms, &mut c.extra);
        c.minors = ms.iter().map(|m| m.0).collect();
    }
    let (w, d) = (c.major_type(t), ind(c.ind).unwrap());
    let prop = t.cx.is_prop(w);
    let again = |t: &mut Tr, c: &Cases| changed.then(|| { let e = c.term(t); t.check(e, p, s) });
    let mut es = vec![e, p];
    let mut m = c.minors.first().copied().unwrap_or(e);
    let go = |t: &mut Tr, k: usize, xs: &[E]| { let b = t.cx.beta(c.minors[k], &[xs, &c.extra].concat()); let b = simplify(t, b); t.check(b, p, s) };
    if c.ind == k.eq {
        if c.how == R::Rec { return again(t, &c) }
        let f = t.cx.mk(Const(named("Eq.rec"), c.ls));
        let r = t.cx.apps(f, &[&c.ps[..], &[c.motive, c.minors[0], c.idx[0], c.major], &c.extra].concat());
        return Some(t.check(r, p, s));
    }
    if c.ind == k.and || c.ind == k.iff {
        let and = c.ind == k.and;
        let (h, s1, q) = if and { scrutinee(t, c.major, w, |s| matches!(s, Shape::And(..)), Shape::And(EL, EL)) } else { scrutinee(t, c.major, w, |s| matches!(s, Shape::Iff(..)), Shape::Iff(EL, EL)) };
        let (Shape::And(a, b) | Shape::Iff(a, b)) = t.shape(s1) else { unreachable!() };
        let ys = t.cx.spine(q).1;
        let parts = if and { [(ys[0], a), (ys[1], b)] } else { [(t.cx.mk(Pi(ys[0], ys[1])), t.sh(Shape::Pi(Some(a), b))), (t.cx.mk(Pi(ys[1], ys[0])), t.sh(Shape::Pi(Some(b), a)))] };
        es.push(q);
        let xs = parts.map(|(y, a)| field(t, &mut m, u32::MAX, y, proof_tag(a), &mut es));
        let b = go(t, 0, &xs);
        return Some(split(t, h, &xs, b));
    }
    if c.ind == k.fals {
        let (no, q) = (t.sh(Shape::False), t.cx.konst(k.fals, &[]));
        let h = t.check(c.major, q, no);
        if s == no || matches!(t.l.o.n(bare(t, h)), AN::Raw(r, _) if t.l.o.text(r) == CC) { return Some(h) }
        let (ty, l) = (t.form_ty(s, p), t.form_lev(s, p));
        let f = t.l.o.global("absurd", &l);
        let f = t.l.o.named(f, Mode::Implicit, "A", ty);
        return Some(t.l.o.app(f, h));
    }
    let nonempty = show(c.ind) == "Nonempty";
    if c.ind == k.exists || c.ind == k.or || nonempty {
        let key = t.site(e, "obtain")?;
        if c.ind == k.or && (t.cx.is(c.major, "Classical.em") || t.cx.is(c.major, "Decidable.em") || t.cx.is(c.major, "em")) {
            let r = by_cases(t, e, c.ps[0], c.minors[0], c.minors[1], &c.extra, p, s)?;
            return Some(t.mark(key, r));
        }
        let (goal, mm) = (t.form_ty(s, p), mere(t, s, p)?);
        let r = if nonempty {
            let (h, tag, ty) = (t.check(c.major, w, EL), t.first_tag(c.ps[0]), t.ty(c.ps[0]));
            let x = field(t, &mut m, u32::MAX, c.ps[0], tag, &mut es);
            let (b, v) = (go(t, 0, &[x]), t.v(x, false));
            let (b, f) = (t.l.o.lam(v, b), imps(t, "nonempty_elim", &[("α", ty), ("C", goal)]));
            let f = inst(t, f, "m", mm);
            t.l.o.apps(f, &[h, b])
        } else if c.ind == k.exists {
            let (h, s1, q) = scrutinee(t, c.major, w, |s| matches!(s, Shape::Ex(..)), Shape::Ex(EL));
            let (Shape::Ex(b), ys) = (t.shape(s1), t.cx.spine(q).1) else { unreachable!() };
            es.push(q);
            let tag = t.first_tag(ys[0]);
            let x = field(t, &mut m, ys[1], ys[0], tag, &mut es);
            let px = t.cx.beta(ys[1], &[x]);
            let hx = field(t, &mut m, u32::MAX, px, proof_tag(b), &mut es);
            let (body, ty, fam, vs) = (go(t, 0, &[x, hx]), t.ty(ys[0]), t.form_ty(b, px), [t.v(x, false), t.v(hx, false)]);
            let (body, fam) = (t.l.o.lams(&vs, body), t.l.o.lam(vs[0], fam));
            let f = imps(t, "obtain", &[("α", ty), ("P", fam), ("C", goal)]);
            let f = inst(t, f, "m", mm);
            obtain_more(t, ty, vs, h, body).unwrap_or_else(|| t.l.o.apps(f, &[h, body]))
        } else {
            let (h, s1, q) = scrutinee(t, c.major, w, |s| matches!(s, Shape::Or(..)), Shape::Or(EL, EL));
            let (Shape::Or(a, b), ys) = (t.shape(s1), t.cx.spine(q).1) else { unreachable!() };
            es.push(q);
            let fs = [(0, a), (1, b)].map(|(i, a)| { let mut m = c.minors[i]; let x = field(t, &mut m, u32::MAX, ys[i], proof_tag(a), &mut es.clone()); let (b, v) = (go(t, i, &[x]), t.v(x, false)); eta(t, v, b) });
            let ts = [t.form_ty(a, ys[0]), t.form_ty(b, ys[1])];
            let f = imps(t, "or_elim", &[("A", ts[0]), ("B", ts[1]), ("C", goal)]);
            let f = inst(t, f, "m", mm);
            t.l.o.apps(f, &[h, fs[0], fs[1]])
        };
        return Some(t.mark(key, r));
    }
    if d.structure_like() {
        let n = c.fields(0);
        if n == 0 { return Some(go(t, 0, &[])) }
        let proj = |t: &mut Tr, x: E| (0..n).map(|i| t.cx.mk(Proj(c.ind, i as u32, x))).collect::<Vec<E>>();
        if !prop {
            let (ils, xs) = (c.levels(t), proj(t, c.major));
            let (u, sig) = (t.use_sig(c.ind, ils).0, t.use_sig(d.ctors[0], ils).1);
            // a pair, with the names of its parts
            if n == 2 && matches!(t.cx.n(c.major), Local(..) | LetLocal(..)) && under(t, m, 2).is_some() && crate::base::field_label(u.item, 0) == "0" && crate::base::field_label(u.item, 1) == "1" && t.site(e, "pair").is_some() {
                let mut ty = t.cx.const_type(d.ctors[0], ils);
                for _ in &c.ps { let Pi(_, b) = t.cx.n(ty) else { return None }; ty = b }
                let (mut ty, mut ys) = (t.cx.inst(ty, &c.ps), vec![]);
                for i in 0..2 {
                    let (Pi(a, b), l) = (t.cx.n(ty), t.cx.above(&es)) else { return None };
                    let y = match sig.params[c.ps.len() + i].kind { PK::Proof(h) => t.cx.local(l, a, proof_tag(h)), _ => t.cx.let_local(l, a, xs[i], DATA) };
                    if let Some(&(name, _)) = t.cx.binder.get(&m) { t.l.hints.entry(y).or_insert(name); }
                    let Lam(_, r) = t.cx.n(m) else { unreachable!() };
                    m = r;
                    es.push(y); ys.push(y);
                    ty = t.cx.inst(b, &[y]);
                }
                let (b, h) = (go(t, 0, &ys), t.val(c.major));
                return Some(split(t, h, &ys, b));
            }
            if crate::base::made(c.ind).is_some() && !t.l.dec.sure { let k = t.site(e, "made")?; let r = go(t, 0, &xs); return Some(t.mark(k, r)) }
            return Some(go(t, 0, &xs));
        }
        for i in 0..n { let f = t.cx.field_type(w, i as u32, c.major); if !t.cx.is_prop(f) { return again(t, &c) } }
        let rec = t.shape_of(w, Style::Native, false);
        if matches!(t.cx.n(c.major), Local(_, u, tag) if tag == proof_tag(rec) && t.cx.head_const(u) == Some(c.ind)) { let xs = proj(t, c.major); return Some(go(t, 0, &xs)) }
        let (h, s1, q) = t.infer(c.major);
        let h = t.coerce(h, s1, q, rec, w);
        let x = t.fresh(u32::MAX, w, proof_tag(rec), &es);
        let xs = proj(t, x);
        let (b, v) = (go(t, 0, &xs), t.v(x, false));
        let ty = if t.l.o.inferable(h) { g(t, "_") } else { t.form_ty(rec, w) };
        return Some(t.l.o.mk(AN::Let(v, ty, h, b)));
    }
    if show(c.ind) == "Nat.le" && !t.l.dec.sure { if let Some(b) = never_le(t, &c, p) { return Some(t.check(b, p, s)) } }
    if show(c.ind) == "List.Mem" && c.how == R::Cases && !t.l.dec.sure { if let Some(k) = t.site(e, "members") { let whole = c.term(t); match members_of(t, whole, &c) {
        Some(Ok(b)) => { let b = simplify(t, b); let r = t.check(b, p, s); return Some(t.mark(k, r)) }
        Some(Err((m, at, more))) => {
            let Lam(a, b) = t.cx.n(m) else { return None };
            let all = t.cx.remk(m, Pi(a, b));
            let sh = t.shape_of(all, Style::Native, false);
            let Shape::Pi(_, rest) = t.shape(sh) else { return None };
            let r = fin_cases(t, m, rest, &at)?;
            let r = typed(t, r, sh, all);
            let (r, s1, q) = t.apply_proof(r, sh, all, &[&c.ps[1..2], &more[..]].concat());
            let r = t.coerce(r, s1, q, s, p);
            return Some(t.mark(k, r));
        }
        None => {}
    } } }
    if prop {
        if crate::ind::by_family(c.ind) && c.how == R::Cases && !t.l.dec.sure && c.extra.first().is_some_and(|&x| is_refl(t, x)) && { let l = c.levels(t); !t.use_sig(c.ind, l).0.uniform } { let whole = c.term(t); if let Some(r) = attempt(|| crate::dec_cases::helper(t, whole, &c, p, s)).ok().flatten() { return Some(r) } }
        if crate::ind::by_family(c.ind) && level::item_mask(t.l.item).0 != c.c { if let Some(key) = t.site(e, "elim") { if let Some(r) = elim(t, e, &c, w, p, s) { return Some(t.mark(key, r)) } } }
        return again(t, &c);
    }
    if show(c.ind) == "Decidable" && c.constant(t).is_some() {
        if let Some(key) = t.site(e, "obtain") { if let Some(r) = by_cases(t, e, c.ps[0], c.minors[1], c.minors[0], &c.extra, p, s) { return Some(t.mark(key, r)) } }
    }
    if c.how == R::Cases && !t.l.dec.sure { let whole = c.term(t); if let Some(r) = attempt(|| crate::dec_cases::helper(t, whole, &c, p, s)).ok().flatten() { return Some(r) } }
    if !t.l.dec.sure { if let Some(b) = unboxed(t, &c) { if let Some(k) = t.site(e, "unboxed") { let b = simplify(t, b); if let Ok(r) = attempt(|| t.check(b, p, s)) { return Some(t.mark(k, r)) } } } }
    if d.nested == 0 { if let Some(key) = t.site(e, "elim") { if let Some(r) = elim(t, e, &c, w, p, s) { return Some(t.mark(key, r)) } } }
    again(t, &c)
}
/// obtain h λ a k. obtain k λ b …  as obtain₂ h λ a b …
fn obtain_more(t: &mut Tr, ty: A, [x, k]: [V; 2], h: A, body: A) -> Option<A> {
    let (AN::Lam(_, b), AN::Lam(..)) = (t.l.o.n(body), t.l.o.n(body)) else { return None };
    let AN::Lam(_, b) = t.l.o.n(b) else { return None };
    let AN::App(f, rest) = t.l.o.n(bare(t, b)) else { return None };
    let AN::App(mut f, y) = t.l.o.n(f) else { return None };
    if t.l.o.n(y) != AN::Var(k) || free(t, rest, k) { return None }
    let mut ys = vec![];
    while let AN::Named(g, _, _, y) = t.l.o.n(f) { ys.push(y); f = g }
    let name = if is_global(t, f, "obtain") { "obtain₂" } else if is_global(t, f, "obtain₂") { "obtain₃" } else { return None };
    ys.reverse();
    let n = ys.len();
    if ys.iter().any(|&y| free(t, y, k)) || free(t, ys[n - 2], x) { return None }
    let mut r = vec![("{α", ty)];
    for i in 0..n - 2 { r.push((if i == n - 3 { "{P" } else { ["{β", "{γ"][i] }, t.l.o.lam(x, ys[i]))) }
    r.extend([("{C", ys[n - 2]), ("⦃m", ys[n - 1]), ("", h), ("", t.l.o.lam(x, rest))]);
    Some(t.at(name, "", &r))
}
/// ∣ (a, ∣ (b, h) ∣₁) ∣₁ as witness₂ a b h
fn witness_more(t: &mut Tr, [x, h]: [A; 2]) -> Option<A> {
    let AN::Raw(s, l) = t.l.o.n(h) else { return None };
    let (s, l) = (t.l.o.text(s).to_string(), t.l.o.lists[l as usize].clone());
    let (name, rest) = match &*s { "c∣ $ ∣₁" => { let AN::Tuple(ys) = t.l.o.n(l[0]) else { return None }; ("witness₂", t.l.o.lists[ys as usize].clone()) } "c$g $ $ $" if is_global(t, l[0], "witness₂") => ("witness₃", l[1..].to_vec()), _ => return None };
    let f = g(t, name);
    Some(t.l.o.raw(&format!("c$g{}", " $".repeat(rest.len() + 1)), &[&[f, x], &rest[..]].concat()))
}
fn by_cases(t: &mut Tr, e: E, q: E, yes: E, no: E, extra: &[E], p: E, s: Sh) -> Option<A> {
    let sq = t.shape_of(q, Style::Native, false);
    let (m, not, nq) = (mere(t, sq, q)?, t.sh(Shape::Not(sq)), t.cx.call("Not", &[], &[q]));
    let fs = [(yes, q, sq), (no, nq, not)].map(|(f, q, sq)| {
        let mut m = f;
        let x = field(t, &mut m, u32::MAX, q, proof_tag(sq), &mut vec![e, p]);
        let b = t.cx.beta(f, &[&[x], extra].concat());
        let (b, v) = (t.check(b, p, s), t.v(x, false));
        eta(t, v, b)
    });
    let (f, ty, goal) = (g(t, "by_em"), t.form_ty(sq, q), t.form_ty(s, p));
    let f = t.l.o.app(f, ty);
    let f = t.l.o.named(f, Mode::Implicit, "C", goal);
    let f = inst(t, f, "m", m);
    Some(t.l.o.apps(f, &fs))
}

/// λ v. b, contracted.
fn eta(t: &mut Tr, v: V, b: A) -> A {
    if let AN::Mark(k, x) = t.l.o.n(b) { let r = eta(t, v, x); return if let AN::Lam(..) = t.l.o.n(r) { t.l.o.lam(v, b) } else { t.l.o.mk(AN::Mark(k, r)) } }
    if let AN::App(f, x) = t.l.o.n(b) { if t.l.o.n(x) == AN::Var(v) && !free(t, f, v) { return f } }
    t.l.o.lam(v, b)
}
/// The shape s suits a proposition whose native shape is n.
pub fn suits(t: &mut Tr, s: Sh, n: Sh) -> bool {
    if s == EL || s == n { return true }
    match (t.shape(s), t.shape(n)) {
        (Shape::Pi(d, c), Shape::Pi(d2, c2)) => (match (d, d2) { (Some(d), Some(d2)) => suits(t, d, d2), (None, None) => true, _ => false }) && suits(t, c, c2),
        (Shape::And(a, b), Shape::And(c, d)) | (Shape::Iff(a, b), Shape::Iff(c, d)) | (Shape::Or(a, b), Shape::Or(c, d)) => suits(t, a, c) && suits(t, b, d),
        (Shape::Not(a), Shape::Not(b)) | (Shape::Ex(a), Shape::Ex(b)) => suits(t, a, b),
        _ => false,
    }
}
/// Locals for the n binders of the family f of type ty, and the body.
pub fn open_family(t: &mut Tr, f: E, mut ty: E, n: usize, es: &[E]) -> (Vec<E>, E) {
    let (mut xs, mut b, mut es) = (vec![], f, es.to_vec());
    es.push(f);
    for _ in 0..n {
        let Pi(d, r) = t.cx.n(ty) else { crate::fail!("dec", "no family") };
        let (named, d) = if let Lam(d2, _) = t.cx.n(b) { (b, d2) } else { (ty, d) };
        let tag = t.first_tag(d);
        let x = t.fresh(named, d, tag, &es);
        es.push(x); xs.push(x);
        ty = t.cx.inst(r, &[x]);
        b = t.cx.beta(b, &[x]);
    }
    (xs, b)
}
fn elim(t: &mut Tr, e: E, c: &Cases, w: E, p: E, s: Sh) -> Option<A> {
    let (d, ils, np) = (ind(c.ind).unwrap(), c.levels(t), c.ps.len());
    let mut names = vec![];
    for &k in &d.ctors {
        let (u, _) = t.use_sig(k, ils);
        names.push(match crate::base::row(u.item, "main") { Some(r) => if r.open == "con" || r.antt.starts_with("Int-") && env().shut_rec.is_none() { r.antt.clone() } else { return None }, None => t.name(u.item, "con") });
    }
    let mut ty = t.cx.const_type(c.c, c.ls);
    for _ in 0..np { let Pi(_, b) = t.cx.n(ty) else { return None }; ty = b }
    let ty = t.cx.inst(ty, &c.ps);
    let Pi(mt, rest) = t.cx.n(ty) else { return None };
    let plain = c.idx.is_empty() && c.constant(t).is_some() && (c.extra.is_empty() || !c.inductive());
    let (ys, body) = open_family(t, c.motive, mt, c.idx.len() + 1, &[e, p]);
    let native = t.shape_of(body, Style::Native, false);
    let sm = if plain { s } else if c.extra.is_empty() && s != EL && suits(t, s, native) { s } else { native };
    let motive = if plain && c.inductive() { lams(t, &ys, p) } else { c.motive };
    let base = t.cx.above(&[e, p]);
    let m = t.cx.local(base, mt, 0);
    let mut r = t.cx.inst(rest, &[m]);
    if c.how != R::Rec { for &x in c.idx.iter().chain([&c.major]) { let Pi(_, b) = t.cx.n(r) else { return None }; r = t.cx.inst(b, &[x]) } }
    // a predicate goes by its family: a recursive premise is a member of it, and close makes the proof
    let family = if crate::ind::by_family(c.ind) { let u = t.use_sig(c.ind, ils).0; if u.uniform { return None } Some(crate::ind::family_tags(t, u.item)?) } else { None };
    let part = |t: &mut Tr, name: &'static str, w: E, more: &str| { let (u, s) = t.use_sig(c.ind, ils); let (n, ty, xs) = (t.name(u.item, name), t.cx.const_type(c.ind, ils), t.cx.spine(w).1);
        let g = t.l.o.global(&n, &[&u.alevels[..], more].iter().filter(|x| !x.is_empty()).copied().collect::<Vec<_>>().join(", ")); t.telescope(g, ty, &s, &s.takes, &xs, true).0 };
    let closed = |t: &mut Tr, x: E, a: A| { let w = t.cx.local_type(x); let w = if t.cx.head_const(w) == Some(c.ind) { w } else { t.cx.whnf(w) }; let (f, v) = (part(t, "close", w, ""), t.v(x, false)); let y = t.l.o.var(v); let y = t.l.o.app(f, y); crate::ind::subst(&mut t.l.o, a, &[(v, y)].into_iter().collect()) };
    let mut cases = vec![];
    for (k, &con) in d.ctors.iter().enumerate() {
        let Pi(mut a, b) = t.cx.n(r) else { return None };
        r = t.cx.inst(b, &[c.minors[k]]);
        let (sig, n) = (t.use_sig(con, ils).1, c.fields(k));
        let (mut xs, mut es, mut minor, mut hyps) = (vec![], vec![e, p, m], c.minors[k], Map::default());
        while let Pi(dom, b) = t.cx.n(a) {
            let real = t.cx.subst(dom, &[m], &[motive]);
            let x = if xs.len() < n {
                let tag = if let Some(f) = &family { f[k][xs.len()].unwrap_or(proof_tag(EL)) } else if let PK::Proof(h) = sig.params[np + xs.len()].kind { proof_tag(h) } else { DATA };
                field(t, &mut minor, a, real, tag, &mut es)
            } else {
                let l = t.cx.above(&es);
                let (zs, end) = t.cx.open_pis(dom, l, usize::MAX);
                let mut sh = sm;
                for &z in zs.iter().rev() { let u = t.cx.local_type(z); let d = t.cx.is_prop(u).then_some(EL); sh = t.sh(Shape::Pi(d, sh)) }
                let of = t.cx.head(*t.cx.spine(end).1.last()?);
                let x = field(t, &mut minor, a, real, proof_tag(sh), &mut es);
                hyps.insert(of, x);
                x
            };
            xs.push(x);
            a = t.cx.inst(b, &[x]);
        }
        let b = t.cx.beta(c.minors[k], &[&xs[..], if plain { &c.extra } else { &[] }].concat());
        let b = simplify(t, b);
        let body = if plain { t.check(b, p, s) } else { let end = t.cx.subst(a, &[m], &[motive]); t.check(b, end, sm) };
        let mut body = body;
        if let Some(f) = &family { for i in 0..n { if f[k][i].is_none() { body = closed(t, xs[i], body) } } }
        let (mut vs, mut shape) = (vec![], String::new());
        for &x in &xs[..n] {
            vs.push(t.v(x, false));
            if let Some(&h) = hyps.get(&x) { vs.push(t.v(h, false)); shape.push_str("rh") } else { shape.push('x') }
        }
        let f = g(t, &names[k]);
        cases.push(t.l.o.case(f, &shape, &vs, body));
    }
    if family.is_some() {
        let q = if plain { p } else { t.cx.beta(c.motive, &[&c.idx[..], &[c.major]].concat()) };
        let (m, goal, l, h) = (mere(t, sm, q)?, t.form_ty(sm, q), t.form_lev(sm, q), t.check(c.major, w, EL));
        let v = t.l.o.new_var("d", 0);
        let x = t.l.o.var(v);
        let r = if plain { t.l.o.elim(x, &[], &cases) } else {
            let (f, vs) = (t.form_ty(sm, body), ys.iter().map(|&y| t.v(y, false)).collect::<Vec<_>>());
            let f = closed(t, *ys.last().unwrap(), f);
            let f = t.l.o.lams(&vs, f);
            t.l.o.elim(x, &[f], &cases)
        };
        let (f, r) = (part(t, "open", w, &l), t.l.o.lam(v, r));
        let f = t.l.o.named(f, Mode::Implicit, "Goal", goal);
        let f = inst(t, f, "mGoal", m);
        let r = t.l.o.apps(f, &[h, r]);
        if plain { return Some(r) }
        let (r, s1, q) = t.apply_proof(r, sm, q, &c.extra);
        return Some(t.coerce(r, s1, q, s, p));
    }
    let mut x = t.data_arg(c.major, w);
    if !t.l.o.inferable(x) { let u = t.ty(w); x = t.l.o.mk(AN::Ann(u, x)) }
    if plain { return Some(t.l.o.elim(x, &[], &cases)) }
    let (f, vs) = (t.form_ty(sm, body), ys.iter().map(|&y| t.v(y, false)).collect::<Vec<_>>());
    let f = t.l.o.lams(&vs, f);
    let r = t.l.o.elim(x, &[f], &cases);
    if c.idx.is_empty() && !d.reflexive && d.all.len() == 1 { t.l.dec.elim.simple_types.insert(r); }
    let q = t.cx.beta(c.motive, &[&c.idx[..], &[c.major]].concat());
    let (r, s1, q) = t.apply_proof(r, sm, q, &c.extra);
    Some(t.coerce(r, s1, q, s, p))
}
fn lam(t: &mut Tr, e: E, p: E, s: Sh) -> A {
    if let Some(r) = fold(t, e, p, s, |s| matches!(s, Shape::Pi(..) | Shape::Not(_))) { return r }
    if !t.l.dec.sure { if let Some(r) = attempt(|| inside(t, e, p, s)).ok().flatten() { return r } }
    let r = t.check_new(e, p, s);
    let AN::Lam(v, b) = t.l.o.n(r) else { return r };
    if let AN::Elim(x, ms, cs) = t.l.o.n(bare(t, b)) {
        let (ms, cs) = (t.l.o.lists[ms as usize].clone(), t.l.o.lists[cs as usize].clone());
        let one = ms.len() == 1 && matches!(t.l.o.n(ms[0]), AN::Lam(_, b) if !matches!(t.l.o.n(b), AN::Lam(..)));
        if t.l.o.n(x) == AN::Var(v) && (one || ms.is_empty()) && !cs.is_empty() && !t.l.o.variables(&[&ms[..], &cs].concat()).contains(&v) {
            let text = format!("celim [ {} ]", vec!["$,"; cs.len()].join(" | "));
            let f = t.l.o.raw(&text, &cs);
            return if let AN::Mark(k, _) = t.l.o.n(b) { t.l.o.mk(AN::Mark(k, f)) } else { f };
        }
    }
    eta(t, v, b)
}
/// Introductions, against a goal of any shape.
fn intro(t: &mut Tr, e: E, r: R, xs: &[E], p: E, s: Sh) -> Option<A> {
    let n = match r { R::TrueI => 0, R::OrI(_) => 3, _ => 4 };
    if xs.len() != n { return None }
    let k = t.known.clone();
    let head = match r { R::TrueI => k.tru, R::OrI(_) => k.or, R::AndI => k.and, R::IffI => k.iff, _ => k.exists };
    match (r, t.shape(s)) {
        (R::AndI, Shape::And(..)) | (R::IffI, Shape::Iff(..)) => return None,
        (R::TrueI, Shape::True) => return Some(t.base("tt", "0", &[])),
        (R::ExI, Shape::Ex(b)) => {
            let ys = t.cx.spine(p).1;
            let q = t.cx.beta(ys[1], &[xs[2]]);
            let r = [t.first_arg(xs[2], ys[0]), t.check(xs[3], q, b)];
            if let Some(w) = witness_more(t, r) { return Some(w) }
            let r = t.l.o.tuple(&r);
            return Some(t.l.o.raw("c∣ $ ∣₁", &[r]));
        }
        (R::OrI(left), Shape::Or(a, b)) => {
            let ys = t.cx.spine(p).1;
            let (h, ts) = (if left { t.check(xs[2], ys[0], a) } else { t.check(xs[2], ys[1], b) }, [t.form_ty(a, ys[0]), t.form_ty(b, ys[1])]);
            let f = imps(t, if left { "or_inl" } else { "or_inr" }, &[("A", ts[0]), ("B", ts[1])]);
            return Some(t.l.o.app(f, h));
        }
        _ => {}
    }
    let w = t.cx.infer(e);
    let (f, ys) = t.cx.spine(w);
    if t.cx.head_const(f) != Some(head) { return None }
    let h = match r {
        R::TrueI => g(t, "in_true"),
        R::ExI => {
            let (l, a, pr) = t.ex_parts(&ys);
            let q = t.cx.beta(ys[1], &[xs[2]]);
            let r = [t.first_arg(xs[2], ys[0]), t.check(xs[3], q, EL)];
            let f = t.l.o.global("in_ex", &l);
            let f = t.l.o.named(f, Mode::Implicit, "α", a);
            let f = t.l.o.named(f, Mode::Implicit, "p", pr);
            t.l.o.apps(f, &r)
        }
        _ => {
            let (u, v) = (t.val(ys[0]), t.val(ys[1]));
            let (name, r) = match r {
                R::OrI(left) => (if left { "in_left" } else { "in_right" }, vec![t.check(xs[2], ys[!left as usize], EL)]),
                R::AndI => ("in_and", vec![t.check(xs[2], ys[0], EL), t.check(xs[3], ys[1], EL)]),
                _ => { let sh = t.sh(Shape::Pi(Some(EL), EL)); ("in_iff", [0, 1].map(|i| { let q = t.cx.mk(Pi(ys[i], ys[1 - i])); t.check(xs[2 + i], q, sh) }).to_vec()) }
            };
            let f = imps(t, name, &[("p", u), ("q", v)]);
            t.l.o.apps(f, &r)
        }
    };
    Some(t.coerce(h, EL, w, s, p))
}
pub fn inline(t: &mut Tr, c: Name, ls: Ls, xs: &[E], r: R) -> Option<E> {
    let bs = env().binders(decl(c).ty);
    if r == R::Aux {
        let own = show(level::item_const(t.l.item).0);
        let Kind::Thm(v) = decl(c).kind else { return None };
        if t.l.sites.frozen || crate::dec_arith::solver_made(c) || env().size(v) > if show(c).rsplit_once('.')?.0.ends_with(own) { 200_000 } else { 1500 } { return None }
    }
    let least = if decl(c).matcher { bs.len() } else { bs.iter().rposition(|b| b.1 != Bi::Explicit).map_or(0, |k| k + 1) };
    if xs.len() < least { return None }
    let v = t.cx.const_value(c, ls)?;
    if decl(c).matcher { rename(t, v, &mut vec![], bs.len(), xs, &mut Set::default()) }
    let b = t.cx.beta(v, xs);
    Some(simplify(t, b))
}
fn only_checked(t: &mut Tr, e: E, c: Name, ls: Ls, r: R, xs: &[E], p: E, s: Sh) -> Option<A> {
    match r {
        R::Cases | R::RecOn | R::Rec => { let cs = Cases::of(t, c, ls, r, xs)?; cases(t, e, cs, p, s) }
        R::Brec => brec(t, e, c, ls, xs, p, s),
        R::Dite | R::ByCases => {
            let (q, k) = if r == R::Dite { (*xs.get(1)?, 3) } else { (*xs.first()?, if show(c).starts_with('D') { 3 } else { 2 }) };
            if xs.len() < k + 2 { return None }
            let key = t.site(e, "obtain")?;
            let a = by_cases(t, e, q, xs[k], xs[k + 1], &xs[k + 2..], p, s)?;
            Some(t.mark(key, a))
        }
        R::AndI | R::IffI | R::ExI | R::OrI(_) | R::TrueI => fold(t, e, p, s, |s| matches!((r, s), (R::AndI, Shape::And(..)) | (R::IffI, Shape::Iff(..)) | (R::ExI, Shape::Ex(_)) | (R::OrI(_), Shape::Or(..)))).or_else(|| intro(t, e, r, xs, p, s)),
        R::Twin(_) => fold(t, e, p, s, |_| true),
        R::NoConf if show(c).rsplit_once('.').and_then(|x| find(x.0)).is_some_and(|k| matches!(decl(k).kind, Kind::Ctor { .. })) => {
            let n = env().binders(decl(c).ty).len();
            if xs.len() < n { return None }
            let key = t.site(e, "cc")?;
            let mut ty = t.cx.const_type(c, ls);
            for _ in 0..n - 2 { let Pi(_, b) = t.cx.n(ty) else { return None }; ty = b }
            let ty = t.cx.inst(ty, &xs[..n - 2]);
            let Pi(q, r) = t.cx.n(ty) else { return None };
            let r = t.cx.inst(r, &[xs[n - 2]]);
            let Pi(mut k, _) = t.cx.n(r) else { return None };
            let (path, mut es, mut m, mut ys, mut args) = (t.sh(Shape::Path), vec![e, p], xs[n - 1], vec![], vec![]);
            while let Pi(a, b) = t.cx.n(k) {
                let (f, zs) = t.cx.spine(a);
                let Const(_, l) = t.cx.n(f) else { break };
                let (l, het) = (t.cx.ls(l), t.cx.is(f, "HEq"));
                if !(het && t.soft(zs[0], zs[2]) || t.cx.is(f, "Eq")) { if t.cx.loose(b) > 0 || het { return None } break }
                let eq = t.cx.call("Eq", &l, &[zs[0], zs[1], zs[zs.len() - 1]]);
                let y = field(t, &mut m, k, eq, proof_tag(path), &mut es);
                ys.push((y, eq));
                args.push(if het { t.cx.call("heq_of_eq", &l, &[zs[0], zs[1], zs[3], y]) } else { y });
                k = b;
                if k == xs[env().binders(decl(c).ty).iter().position(|b| show(b.0) == "P")?] { break }
            }
            let b = t.cx.beta(xs[n - 1], &[&args[..], &xs[n..]].concat());
            let b = simplify(t, b);
            let (mut a, h) = (t.check(b, p, s), t.check(xs[n - 2], q, path));
            let h = typed(t, h, path, q);
            let by = apart(t, h, q);
            let by = t.mark(key, by);
            for &(y, eq) in ys.iter().rev() {
                let v = t.v(y, false);
                if !free(t, a, v) { continue }
                let (zs, ws) = (t.cx.spine(eq).1, t.cx.spine(q).1);
                let (con, us) = t.cx.spine(ws[1]);
                let field = match t.cx.head_const(con).map(|k| &decl(k).kind) { Some(&Kind::Ctor { ind: i, params, .. }) if ind(i)?.structure_like() => us[params..].iter().position(|&u| u == zs[1]).map(|k| (i, k)), _ => None };
                let by = match field {
                    Some((i, k)) => {
                        let (x, l) = (t.cx.mk(Var(0)), [t.cx.sort_of(ws[0]), t.cx.sort_of(zs[0])]);
                        let x = t.cx.mk(Proj(i, k as u32, x));
                        let f = t.cx.mk(Lam(ws[0], x));
                        let e = t.cx.call("congrArg", &l, &[ws[0], zs[0], ws[1], ws[2], f, xs[n - 2]]);
                        if t.cx.field_type(ws[0], k as u32, ws[1]) != t.cx.field_type(ws[0], k as u32, ws[2]) { return None }
                        t.check(e, eq, path)
                    }
                    None => by,
                };
                if t.l.o.n(a) == AN::Var(v) { a = by } else { let ty = t.form_ty(path, eq); a = t.l.o.mk(AN::Let(v, ty, by, a)) }
            }
            Some(a)
        }
        R::NoNat | R::NoConf => {
            let h = *xs.last()?;
            if r == R::NoNat && (xs.len() != 5 || t.shape(s) != Shape::False) { return None }
            let q = t.cx.quiet(|c| { let q = c.infer(h); c.whnf(q) });
            let (f, ys) = t.cx.spine(q);
            if t.cx.head_const(f) != Some(t.known.eq) { return None }
            let key = t.site(e, "cc")?;
            let [a, b] = [1, 2].map(|i| { let x = t.cx.whnf(ys[i]); match t.cx.n(x) { Nat(n) => Some(if t.cx.nats[n as usize].to_string() == "0" { u32::MAX } else { u32::MAX - 1 }), _ => t.cx.head_const(x).filter(|&k| matches!(decl(k).kind, Kind::Ctor { .. })).map(|k| match show(k) { "Nat.zero" => u32::MAX, "Nat.succ" => u32::MAX - 1, _ => k }) } });
            if a? == b? { return None }
            let path = t.sh(Shape::Path);
            let h = t.check(h, q, path);
            let h = typed(t, h, path, q);
            let a = apart(t, h, q);
            Some(t.mark(key, a))
        }
        _ => None,
    }
}
pub fn check(t: &mut Tr, e: E, p: E, s: Sh) -> Option<A> {
    if let Lam(..) = t.cx.n(e) { return Some(lam(t, e, p, s)) }
    let (h, xs) = t.cx.spine(e);
    if match t.cx.n(h) { Const(c, _) => decl(c).proj.is_some(), Proj(..) => true, _ => false } { let (a, s1, p1) = t.infer(e); return Some(t.coerce(a, s1, p1, s, p)) }
    let Const(c, ls) = t.cx.n(h) else { return None };
    if t.l.dec.sure {
        if let Some(r) = transport(t, e, c, &xs, p, s) { return Some(r) }
        if let Some(b) = along_iff(t, c, &xs) { return Some(t.check(b, p, s)) }
        if c == t.known.id && xs.len() == 2 { return Some(t.check(xs[1], p, s)) }
    }
    if let ("Eq.rec" | "Eq.ndrec", false) = (show(c), t.l.dec.sure) { if let Some(k) = t.site(e, "transport") { if let Some(r) = transport(t, e, c, &xs, p, s) { return Some(t.mark(k, r)) } } }
    if show(c) == "Filter.mp_mem" { if let Some(b) = upwards(t, e, ls, &xs) { let (k, a) = (t.site(e, "upwards")?, t.check(b, p, s)); return Some(t.mark(k, a)) } }
    let r = rule(c);
    if r == Some(R::Plain) { if let Some(a) = fold(t, e, p, s, |_| true) { return Some(a) } }
    let r = r.filter(|&r| r != R::Plain);
    if let Some(b) = if r.is_none() { direct_lemma(t, c, ls, &xs) } else { None } { return Some(t.check(b, p, s)) }
    if let (Some(R::Rec), Kind::Rec(d), Pi(..)) = (r, &decl(c).kind, t.cx.n(p)) { if xs.len() <= d.major() && xs.len() >= d.major() - d.indices { let b = t.eta(e, d.major() + 1 - xs.len()); return Some(t.check(b, p, s)) } }
    if let (Some(R::AndI | R::IffI | R::ExI | R::OrI(_)), Pi(..)) = (r, t.cx.n(p)) { let n = if let Some(R::OrI(_)) = r { 3 } else { 4 }; if xs.len() < n { let b = t.eta(e, n - xs.len()); return Some(t.check(b, p, s)) } }
    // a lemma short of an implicit argument, as a function
    let sig = t.use_sig(c, ls).1;
    if let (None, Some(k)) = (r, sig.params.get(xs.len()..).and_then(|ps| ps.iter().rposition(|q| q.mode != Mode::Explicit || matches!(q.kind, PK::Type { .. })))) { let b = t.eta(e, k + 1); return Some(t.check(b, p, s)) }
    match r {
        Some(r @ (R::Inline | R::Aux)) => if let Some(b) = inline(t, c, ls, &xs, r) { return Some(t.check(b, p, s)) },
        Some(r) => if let Some(a) = only_checked(t, e, c, ls, r, &xs, p, s) { return Some(a) },
        None => {}
    }
    let (a, s1, p1) = crate::dec_poly::poly(t, e, c, ls, &xs, r, Some((p, s)))?;
    Some(t.coerce(a, s1, p1, s, p))
}
pub fn infer(t: &mut Tr, e: E) -> Option<(A, Sh, E)> {
    let (h, xs) = t.cx.spine(e);
    let state = |t: &mut Tr| { let p = t.cx.infer(e); let p = t.cx.head_beta(p); (t.shape_of(p, Style::Native, false), p) };
    let (c, ls) = match t.cx.n(h) {
        Lam(..) if xs.is_empty() => { let (s, p) = state(t); let a = t.check(e, p, s); return Some((typed(t, a, s, p), s, p)) }
        Const(c, ls) if decl(c).proj.is_none() => (c, ls),
        Const(..) | Proj(..) => return law(t, e),
        _ => return None,
    };
    if let Some(b) = if t.l.dec.sure { along_iff(t, c, &xs) } else { None } { return Some(t.infer(b)) }
    let r = rule(c);
    match r {
        Some(r @ (R::Inline | R::Aux)) => if let Some(b) = inline(t, c, ls, &xs, r) { return Some(t.infer(b)) },
        Some(R::Twin(_) | R::Plain) | None => {}
        Some(r) => {
            let (s, p) = state(t);
            if matches!(r, R::AndI | R::IffI) && xs.len() == 4 { return Some(t.stated(e, p)) }
            if let Some(a) = only_checked(t, e, c, ls, r, &xs, p, s) { return Some((typed(t, a, s, p), s, p)) }
        }
    }
    crate::dec_poly::poly(t, e, c, ls, &xs, r, None)
}

/// Lean's term with idle casts, unused hypotheses and homogeneous HEq out. It goes under binders by the text alone.
pub fn simplify(t: &mut Tr, e: E) -> E {
    let n = t.cx.n(e);
    if !matches!(n, App(..) | Lam(..) | Let(..) | Proj(..)) { return e }
    if let Some(&r) = t.l.dec.elim.simple.get(&e) { return r }
    deep();
    let r = if let App(..) = n {
        let (f, xs) = t.cx.spine(e);
        let g = simplify(t, f);
        let f = if g != f && matches!(t.cx.n(g), App(..)) { let r = t.cx.apps(g, &xs); return simplify(t, r) } else { g };
        let xs: Vec<E> = xs.iter().map(|&x| simplify(t, x)).collect();
        step(t, f, xs)
    } else if let Some(b) = if let Let(_, _, b) = n { (!loose_has(t, b, 0)).then_some(b) } else { None } { let b = lower(t, b, 0); simplify(t, b)
    } else if let Some((v, b)) = match n { Let(a, v, b) if !settled(t) && t.family(a).is_some_and(|f| f.0 > 0 && t.cx.is_zero(f.1)) => Some((v, b)), _ => None } { let b = t.cx.inst(b, &[v]); simplify(t, b)
    } else if let Some(r) = if let Proj(_, i, x) = n { let x = simplify(t, x); made(t, i as usize, x) } else { None } { r
    } else { let m = match n { Lam(a, b) => Lam(a, simplify(t, b)), Let(a, v, b) => Let(a, simplify(t, v), simplify(t, b)), n => n.map(|x, _| simplify(t, x)) }; t.cx.remk(e, m) };
    t.l.dec.elim.simple.insert(e, r);
    t.l.dec.elim.simple.insert(r, r);
    r
}
/// Field i of x, if x is a pair of hypotheses.
fn made(t: &Tr, i: usize, x: E) -> Option<E> { let (f, xs) = t.cx.spine(x); (xs.len() == 4 && (t.cx.is(f, "PProd.mk") || t.cx.is(f, "And.intro"))).then(|| xs[2 + i]) }
fn statement(t: &mut Tr, a: E) -> bool {
    let Const(c, ls) = t.cx.n(t.cx.head(a)) else { return false };
    let mut r = t.cx.const_type(c, ls);
    while let Pi(_, b) = t.cx.n(r) { r = b }
    matches!(t.cx.n(r), Sort(l) if t.cx.is_zero(l))
}
fn step(t: &mut Tr, f: E, mut xs: Vec<E>) -> E {
    if let Lam(_, b) = t.cx.n(f) { if !loose_has(t, b, 0) { let b = lower(t, b, 0); let r = t.cx.apps(b, &xs[1..]); return simplify(t, r) } }
    if let (Lam(..), false) = (t.cx.n(f), settled(t)) { if is_refl(t, xs[0]) || t.cx.is(xs[0], "HEq.refl") { let r = t.cx.beta(f, &xs); return simplify(t, r) } }
    let Const(c, ls) = t.cx.n(f) else { return t.cx.apps(f, &xs) };
    let name = show(c);
    let again = |t: &mut Tr, f: E, xs: &[E]| { let r = t.cx.beta(f, xs); simplify(t, r) };
    match name {
        "Eq.symm" if xs.len() == 4 => { let (g, ys) = t.cx.spine(xs[3]); if ys.len() == 4 && t.cx.is(g, "Eq.symm") { return ys[3] } if is_refl(t, xs[3]) && !settled(t) { return xs[3] } }
        "PProd.fst" | "PProd.snd" | "And.left" | "And.right" if xs.len() >= 3 => if let Some(r) = made(t, (name.ends_with('d') || name == "And.right") as usize, xs[2]) { return again(t, r, &xs[3..]) },
        "letFun" if xs.len() >= 4 => if let Lam(_, b) = t.cx.n(xs[3]) { if !loose_has(t, b, 0) { let b = lower(t, b, 0); return again(t, b, &xs[4..]) } },
        "Eq.mp" | "Eq.mpr" if xs.len() >= 4 && t.cx.is_zero(t.cx.ls(ls)[0]) => if let Some(r) = cast(t, f, name == "Eq.mpr", &xs) { return simplify(t, r) },
        "Iff.mp" | "Iff.mpr" if xs.len() >= 4 && t.cx.is(xs[2], "forall_comm") => {
            if xs.len() >= 6 { return again(t, xs[3], &[&[xs[5], xs[4]], &xs[6..]].concat()) }
            let ys = t.cx.spine(xs[2]).1;
            if let (4, 3, Some(_)) = (xs.len(), ys.len(), under(t, xs[3], 2)) {
                let Lam(_, inner) = t.cx.n(xs[3]) else { unreachable!() };
                let (a, b) = if name == "Iff.mp" { (ys[1], ys[0]) } else { (ys[0], ys[1]) };
                let (g, b, v) = (t.cx.shift(xs[3], 2), t.cx.shift(b, 1), [t.cx.mk(Var(0)), t.cx.mk(Var(1))]);
                let r = t.cx.beta(g, &v);
                let r = t.cx.remk(xs[3], Lam(b, r));
                return t.cx.remk(inner, Lam(a, r));
            }
        }
        s if s.contains("._to_dual_cast_") && matches!(decl(c).kind, Kind::Thm(_)) => { let v = t.cx.const_value(c, ls).unwrap(); let v = t.cx.beta(v, &xs); if is_refl(t, v) { return v } }
        s if s.ends_with(".noConfusion") && xs.len() >= 2 && !settled(t) => if let Some(r) = confusion(t, &xs) { return simplify(t, r) },
        _ if !settled(t) && crate::kernel::boxed(c).is_some_and(|b| b.unwrap == c && xs.len() > b.n && t.cx.head_const(xs[b.n]) == Some(b.wrap)) => {
            let n = crate::kernel::boxed(c).unwrap().n;
            if let Some(&y) = t.cx.spine(xs[n]).1.get(n) { return again(t, y, &xs[n + 1..]) }
        }
        "eq_of_heq" if xs.len() == 4 && !settled(t) && t.cx.is(xs[3], "id") && t.cx.spine(xs[3]).1.last().is_some_and(|&h| t.cx.is(h, "HEq.refl")) => { let l = t.cx.ls(ls); return t.cx.call("Eq.refl", &l, &xs[..2]) }
        "HEq.symm" if xs.len() == 5 && !settled(t) => {
            let (ys, l) = (t.cx.spine(xs[4]).1, t.cx.ls(ls));
            if t.cx.is(xs[4], "HEq.refl") { return xs[4] }
            if t.cx.is(xs[4], "heq_of_eq") && ys.len() == 4 { let h = t.cx.call("Eq.symm", &l, &ys); let h = simplify(t, h); return t.cx.call("heq_of_eq", &l, &[ys[0], ys[2], ys[1], h]) }
        }
        "HEq.casesOn" | "HEq.rec" if xs.len() >= 7 && !settled(t) && t.cx.is_zero(t.cx.ls(ls)[0]) => if let Some(r) = heq_cases(t, f, name == "HEq.rec", ls, &xs) { return r },
        "heq_of_eq" if xs.len() == 4 && !settled(t) && is_refl(t, xs[3]) => { let l = t.cx.ls(ls); return t.cx.call("HEq.refl", &l, &xs[..2]) }
        s if !settled(t) && s.rsplit('.').next().unwrap().starts_with("hcongr_") && xs.len() >= env().binders(decl(c).ty).len() && level::item_mask(t.l.item).0 != c => { let v = t.cx.const_value(c, ls).unwrap(); return again(t, v, &xs) }
        "eq_of_heq" if xs.len() == 4 => if let Some(r) = homogeneous(t, ls, xs[3]) { return r },
        "Eq.ndrec" | "Eq.rec" | "Eq.casesOn" | "Eq.recOn" if xs.len() >= 6 && t.cx.is_zero(t.cx.ls(ls)[0]) => {
            let on = name.ends_with("On");
            let (bound, m, h) = (if name == "Eq.ndrec" { 1 } else { 2 }, if on { 5 } else { 3 }, if on { 4 } else { 5 });
            if under(t, xs[2], bound).is_some_and(|b| (0..bound as u32).all(|k| !loose_has(t, b, k))) || statement(t, xs[0]) || is_refl(t, xs[h]) { return again(t, xs[m], &xs[6..]) }
            // cases h
            if let (true, true, Some(Pi(a, _))) = (on, xs.len() > 6 && is_refl(t, xs[6]), under(t, xs[2], 2).map(|b| t.cx.n(b))) {
                if t.cx.is(a, "Eq") {
                    let l = t.cx.ls(ls)[1];
                    let s = t.cx.call("Eq.symm", &[l], &[xs[0], xs[1], xs[3], xs[4]]);
                    let s = simplify(t, s);
                    if xs.len() < 8 || !t.cx.is(xs[7], "HEq.refl") { return again(t, xs[5], &[&[s], &xs[7..]].concat()) }
                    let y = t.cx.local(1 << 30, f, 0);
                    let r = again(t, xs[5], &[&[s, y], &xs[8..]].concat());
                    if t.cx.level(r) < 1 << 30 { return r }
                }
            }
            let (mut extra, mut ms) = (xs.split_off(6), [(xs[m], 0)]);
            let less = prune(t, &mut xs[2], bound, &mut ms, &mut extra);
            xs[m] = ms[0].0;
            xs.extend(extra);
            if less && !settled(t) { return step(t, f, xs) }
        }
        _ => if let Some(mut cs) = if rule(c) == Some(R::Cases) { Cases::of(t, c, ls, R::Cases, &xs).filter(|c| !c.extra.is_empty()) } else { None } {
            if decl(c).levels.len() == decl(cs.ind).levels.len() || t.cx.is_zero(t.cx.ls(ls)[0]) {
                let mut ms: Vec<(E, usize)> = cs.minors.iter().enumerate().map(|(i, &m)| (m, cs.fields(i))).collect();
                if prune(t, &mut cs.motive, cs.idx.len() + 1, &mut ms, &mut cs.extra) {
                    cs.minors = ms.iter().map(|m| simplify(t, m.0)).collect();
                    return cs.term(t);
                }
            }
        },
    }
    t.cx.apps(f, &xs)
}
/// Cases on h : a ≍ b, as a use of h.
fn heq_cases(t: &mut Tr, f: E, rec: bool, ls: Ls, xs: &[E]) -> Option<E> {
    let (m, ty, b, h) = if rec { (xs[3], xs[4], xs[5], xs[6]) } else { (xs[6], xs[3], xs[4], xs[5]) };
    if t.cx.is(h, "HEq.refl") { let r = t.cx.beta(m, &xs[7..]); return Some(simplify(t, r)) }
    let (mut q, mut ys, l, hole) = (under(t, xs[2], 3)?, vec![], t.cx.ls(ls), t.cx.local(1 << 30, f, 0));
    for (k, &x) in xs[7..].iter().enumerate() {
        let Pi(a, r) = t.cx.n(q) else { break };
        let (last, k) = (t.cx.spine(a).1.last().map(|&y| t.cx.n(y)), k as u32);
        ys.push(if last == Some(Var(2 + k)) && is_refl(t, x) && (ty == xs[0] || t.cx.loose(ty) + t.cx.loose(xs[0]) == 0 && t.soft(ty, xs[0])) { x }
            else if last == Some(Var(1 + k)) && t.cx.is(x, "HEq.refl") { let s = t.cx.call("HEq.symm", &l[1..], &[xs[0], ty, xs[1], b, h]); simplify(t, s) }
            else if last == Some(Var(k)) && t.cx.is(x, "HEq.refl") { hole } else { break });
        q = r
    }
    if ys.is_empty() || (0..3).any(|k| loose_has(t, q, k + ys.len() as u32)) { return None }
    let r = t.cx.beta(m, &[&ys[..], &xs[7 + ys.len()..]].concat());
    let r = simplify(t, r);
    (t.cx.level(r) < 1 << 30).then_some(r)
}
/// noConfusion rfl k as k rfl … rfl
fn confusion(t: &mut Tr, xs: &[E]) -> Option<E> {
    let at = (1..xs.len()).find(|&i| matches!(t.cx.n(xs[i]), Lam(..)) && (is_refl(t, xs[i - 1]) || t.cx.is(xs[i - 1], "HEq.refl")))?;
    let sides = t.cx.spine(xs[at - 1]).1;
    let Kind::Ctor { params, ind: i, .. } = decl(t.cx.head_const(*sides.get(1)?)?).kind else { return None };
    let (mut k, data) = (xs[at], t.cx.spine(sides[1]).1);
    if ind(i).is_none() || t.cx.loose(sides[1]) > 0 { return None }
    for &x in &data[params..] {
        if t.cx.is_proof(x) { continue }
        let Lam(a, _) = t.cx.n(k) else { return None };
        let (f, ys) = t.cx.spine(a);
        let Const(c, l) = t.cx.n(f) else { return None };
        let (l, n) = (t.cx.ls(l), match show(c) { "Eq" => "Eq.refl", "HEq" => "HEq.refl", _ => return None });
        let r = t.cx.call(n, &l, &ys[..2]);
        k = t.cx.beta(k, &[r]);
    }
    Some(t.cx.beta(k, &xs[at + 1..]))
}
/// A cast of a proof, moved under the arguments that it is applied to.
fn cast(t: &mut Tr, f: E, back: bool, xs: &[E]) -> Option<E> {
    let plain = |t: &Tr, mut h: E| { while t.cx.is(h, "id") { let ys = t.cx.spine(h).1; if ys.len() != 2 { break } h = ys[1] } h };
    let h = plain(t, xs[2]);
    let (g, ys) = t.cx.spine(h);
    let Const(c, ls) = t.cx.n(g) else { return None };
    let z = t.cx.lzero();
    let other = if back { "Eq.mp" } else { "Eq.mpr" };
    if t.cx.is(xs[3], other) { let zs = t.cx.spine(xs[3]).1; if zs.len() == 4 && plain(t, zs[2]) == h { return Some(t.cx.beta(zs[3], &xs[4..])) } }
    match show(c) {
        "Eq.refl" | "rfl" => Some(t.cx.beta(xs[3], &xs[4..])),
        "forall_congr" if ys.len() == 4 && xs.len() > 4 => {
            let r = [ys[1], ys[2], ys[3], xs[3]].map(|y| t.cx.beta(y, &xs[4..5]));
            Some(t.cx.apps(f, &[&r[..], &xs[5..]].concat()))
        }
        "implies_congr" if ys.len() == 6 && xs.len() > 4 => {
            let a = if is_refl(t, plain(t, ys[4])) { xs[4] } else if t.cx.is_zero(t.cx.ls(ls)[0]) { t.cx.call(other, &[z], &[ys[0], ys[1], ys[4], xs[4]]) } else { return None };
            let a = simplify(t, a);
            let r = t.cx.beta(xs[3], &[a]);
            Some(t.cx.apps(f, &[&[ys[2], ys[3], ys[5], r], &xs[5..]].concat()))
        }
        s if s.contains("._to_dual_cast_") => {
            let v = t.cx.const_value(c, ls)?;
            let v = t.cx.beta(v, &ys);
            let zs = t.cx.spine(v).1;
            if is_refl(t, v) { return Some(t.cx.beta(xs[3], &xs[4..])) }
            (zs.len() == 3 && t.cx.is(zs[2], "forall_comm") && (t.cx.is(v, "Iff.eq") || t.cx.is(v, "propext"))).then(|| t.cx.call(if back { "Iff.mpr" } else { "Iff.mp" }, &[], &[&zs[..], &xs[3..]].concat()))
        }
        _ => None,
    }
}
/// h : HEq a b at one type, as an equation.
fn homogeneous(t: &mut Tr, ls: Ls, h: E) -> Option<E> {
    let (f, xs) = t.cx.spine(h);
    let l = t.cx.ls(ls);
    match t.cx.n(f) {
        Lam(..) if !xs.is_empty() => { let r = t.cx.beta(f, &xs); let r = simplify(t, r); homogeneous(t, ls, r) }
        Const(c, l2) => match (show(c), xs.len()) {
            ("HEq.refl", 2) => Some(t.cx.call("Eq.refl", &l, &xs)),
            ("heq_of_eq", 4) => Some(xs[3]),
            ("Eq.ndrec" | "Eq.rec", k @ 6..) if k == 6 || !settled(t) => {
                let n = if show(c) == "Eq.rec" { 2 } else { 1 };
                let (mut nodes, mut b, mut over, mut m) = (vec![], xs[2], vec![], xs[3]);
                for i in 0..n + k - 6 { let (Lam(_, r) | Pi(_, r)) = t.cx.n(b) else { return None }; if matches!(t.cx.n(b), Lam(..)) != (i < n) { return None } nodes.push(b); b = r }
                for _ in 6..k { let Lam(_, r) = t.cx.n(m) else { return None }; over.push(m); m = r }
                let ys = t.cx.spine(b).1;
                if !t.cx.is(b, "HEq") || ys.len() != 4 || ys[0] != ys[2] && (settled(t) || t.cx.loose(ys[0]) + t.cx.loose(ys[2]) > 0 || !t.soft(ys[0], ys[2])) || (0..nodes.len() as u32).any(|k| loose_has(t, ys[0], k)) { return None }
                let mut m = homogeneous(t, ls, m)?;
                let mut q = t.cx.call("Eq", &l, &[ys[0], ys[1], ys[3]]);
                for &y in nodes.iter().rev() { q = match t.cx.n(y) { Lam(a, _) => t.cx.remk(y, Lam(a, q)), Pi(a, _) => t.cx.remk(y, Pi(a, q)), _ => unreachable!() } }
                for &y in over.iter().rev() { let Lam(a, _) = t.cx.n(y) else { unreachable!() }; m = t.cx.remk(y, Lam(a, m)) }
                let f = t.cx.mk(Const(c, l2));
                Some(t.cx.apps(f, &[&[xs[0], xs[1], q, m, xs[4], xs[5]], &xs[6..]].concat()))
            }
            _ => None,
        },
        _ => None,
    }
}
/// The binders of a matcher's value take the names that the alternatives give them.
fn rename(t: &mut Tr, e: E, stack: &mut Vec<E>, n: usize, xs: &[E], seen: &mut Set<E>) {
    match t.cx.n(e) {
        Lam(_, b) => { stack.push(e); rename(t, b, stack, n, xs, seen); stack.pop(); }
        App(..) => {
            if !seen.insert(e) { return }
            let (f, ys) = t.cx.spine(e);
            if let Var(k) = t.cx.n(f) {
                let at = stack.len() - 1 - k as usize;
                if at < n {
                    let mut alt = xs[at];
                    for &y in &ys {
                        let Lam(_, b) = t.cx.n(alt) else { break };
                        if let (Var(j), Some(&name)) = (t.cx.n(y), t.cx.binder.get(&alt)) { let node = stack[stack.len() - 1 - j as usize]; t.cx.binder.insert(node, name); }
                        alt = b
                    }
                }
            }
            for y in ys { rename(t, y, stack, n, xs, seen) }
        }
        _ => {}
    }
}
/// A law that is wanted as it is stored: the field.
pub fn stored_law(t: &mut Tr, mut e: E, p: E, s: Sh) -> Option<A> {
    // an open body copies every law so, that two roads to a structure meet with no η for proofs
    let open = t.l.rec.seen.1 && !t.l.rec.seen.0 && !t.l.paths.theorem;
    // there a theorem that only names a law of a class is that law
    for _ in 0..if open { 4 } else { 0 } {
        fn short(t: &mut Tr, e: E) -> E {
            let Lam(a, b) = t.cx.n(e) else { return e };
            let b = short(t, b);
            match t.cx.n(b) { App(f, x) if t.cx.n(x) == Var(0) && !loose_has(t, f, 0) => lower(t, f, 0), _ => t.cx.remk(e, Lam(a, b)) }
        }
        e = short(t, e);
        let (f, xs) = t.cx.spine(e);
        let Const(c, ls) = t.cx.n(f) else { break };
        if decl(c).proj.is_some() || !matches!(decl(c).kind, Kind::Thm(v) if env().size(v) < 60) { break }
        let v = t.cx.const_value(c, ls)?;
        e = t.cx.beta(v, &xs)
    }
    let (c, e2) = t.as_function(e)?;
    let (pr, Const(_, ls), xs) = (decl(c).proj?, t.cx.n(t.cx.head(e2)), t.cx.spine(e2).1) else { return None };
    if xs.len() != pr.params + 1 || t.cx.is_proof(xs[pr.params]) || !open && (!pr.class || decl(c).instance || !matches!(t.shape(s), Shape::Pi(..))) { return None }
    if t.use_sig(pr.ctor, ls).1.params[pr.params + pr.index].kind != PK::Proof(s) || !open && t.use_sig(c, ls).1.res == Res::Proof(s) { return None }
    let (a, q, _) = t.as_proj(c, ls, &xs);
    if open && !t.has_shape(s, q) { return None }
    Some(t.coerce(a, s, q, s, p))
}
/// A law of a structure, by its native lemma.
fn law(t: &mut Tr, e: E) -> Option<(A, Sh, E)> {
    let (c, e2) = t.as_function(e)?;
    let (pr, Const(_, ls)) = (decl(c).proj?, t.cx.n(t.cx.head(e2))) else { return None };
    if decl(c).instance || !crate::inst::callable(c) || level::resolve(&mut t.cx, c, ls).item == t.l.item { return None }
    let (n, sig) = (t.cx.spine(e2).1.len(), t.use_sig(c, ls).1);
    let Res::Proof(s) = sig.res else { return None };
    if n <= pr.params || sig.params.len() == pr.params + 1 && (s == EL || !pr.class && t.shape(s) == Shape::Rec) { return None }
    if !pr.class {
        // the field itself is as plain
        let (cs, ty) = (t.use_sig(pr.ctor, ls).1, t.cx.const_type(pr.ctor, ls));
        let a = *t.cx.open_pis(ty, 1, pr.params + pr.index + 1).0.last()?;
        let a = t.cx.local_type(a);
        if cs.params[pr.params + pr.index].kind == PK::Proof(t.shape_of(a, Style::Native, false)) { return None }
    }
    let k = t.site(e, "law")?;
    let was = t.l.sites.call.replace(e2);
    let (a, s, p) = t.infer_new(e2);
    t.l.sites.call = was;
    codes_ok(t, a).then(|| (t.mark(k, a), s, p))
}

/// The binder at depth n of e, at the closed term v.
fn fill_binder(t: &mut Tr, e: E, n: usize, v: E) -> E {
    let (Lam(a, b) | Pi(a, b)) = t.cx.n(e) else { return drop_arg(t, e, 0).unwrap_or_else(|| t.cx.app(e, v)) };
    if n == 0 { return t.cx.inst(b, &[v]) }
    let b = fill_binder(t, b, n - 1, v);
    t.cx.remk(e, if let Lam(..) = t.cx.n(e) { Lam(a, b) } else { Pi(a, b) })
}
/// Arguments behind a case analysis whose types do not move with it go into the cases.
fn inward(t: &mut Tr, c: &mut Cases) -> bool {
    let (mut changed, mut j, bound) = (false, 0, c.idx.len() + 1);
    while j < c.extra.len() {
        let Some(mut b) = under(t, c.motive, bound) else { break };
        for _ in 0..j { if let Pi(_, r) = t.cx.n(b) { b = r } }
        let Pi(a, _) = t.cx.n(b) else { break };
        let small = matches!(t.cx.n(c.extra[j]), Local(..)) || t.cx.is(c.extra[j], "PProd.mk") || t.cx.is(c.extra[j], "PUnit.unit");
        if t.cx.loose(a) > 0 || !small || !(0..c.minors.len()).all(|k| under(t, c.minors[k], c.fields(k) + j).is_some()) { j += 1; continue }
        let v = c.extra.remove(j);
        c.motive = fill_binder(t, c.motive, bound + j, v);
        for k in 0..c.minors.len() { c.minors[k] = fill_binder(t, c.minors[k], c.fields(k) + j, v) }
        changed = true;
    }
    changed
}
/// A case analysis of a constructor.
pub fn iota(t: &mut Tr, c: &Cases) -> Option<E> {
    let (f, xs) = t.cx.spine(c.major);
    let Kind::Ctor { index, params, fields, .. } = decl(t.cx.head_const(f)?).kind else { return None };
    if c.inductive() || xs.len() != params + fields { return None }
    let b = t.cx.beta(c.minors[index], &[&xs[params..], &c.extra].concat());
    Some(simplify(t, b))
}
/// Structural recursion that calls itself on fields alone, as induction.
fn brec(t: &mut Tr, e: E, c: Name, ls: Ls, xs: &[E], p: E, s: Sh) -> Option<A> {
    let r = induction(t, e, c, ls, xs, p, false)?;
    let key = t.site(e, "brec")?;
    let a = t.check(r, p, s);
    Some(t.mark(key, a))
}
/// late: what lies deeper than the hypotheses is left as locals of level 0, for filled.
pub fn induction(t: &mut Tr, e: E, c: Name, ls: Ls, xs: &[E], p: E, late: bool) -> Option<E> {
    let name = show(c).strip_suffix(".brecOn")?;
    let (i, rec) = (find(name)?, find(&format!("{name}.rec"))?);
    let d = ind(i)?;
    let (np, n) = (d.params, d.indices + 1);
    if d.all.len() != 1 || d.nested > 0 || xs.len() < np + n + 2 { return None }
    let prop = decl(rec).levels.len() == decl(i).levels.len();
    if prop && (late || t.l.dec.sure) { return None }
    let (motive, f) = (xs[np], xs[np + 1 + n]);
    let mut ty = t.cx.const_type(rec, ls);
    for _ in 0..np { let Pi(_, b) = t.cx.n(ty) else { return None }; ty = b }
    let ty = t.cx.inst(ty, &xs[..np]);
    let Pi(mt, rest) = t.cx.n(ty) else { return None };
    let base = t.cx.above(&[e, p]);
    let m = t.cx.local(base, mt, 0);
    let (mut r, mut minors, hole) = (t.cx.inst(rest, &[m]), vec![], 1 << 29);
    for &con in &d.ctors {
        let Pi(mut a, b) = t.cx.n(r) else { return None };
        r = t.cx.inst(b, &[m]);
        let Kind::Ctor { fields, .. } = decl(con).kind else { unreachable!() };
        let (mut ys, mut nodes) = (vec![], vec![]);
        while let Pi(dom, b) = t.cx.n(a) {
            let real = t.cx.subst(dom, &[m], &[motive]);
            let y = t.cx.local(base + 1 + ys.len() as u32, real, 0);
            ys.push(y); nodes.push(a);
            a = t.cx.inst(b, &[y]);
        }
        let at = t.cx.spine(a).1;
        let g = t.cx.beta(f, &at);
        let mut below = t.cx.quiet(|c| { let u = c.infer(g); let u = c.ensure_pi(u).0; c.whnf(u) });
        let pair = |t: &mut Tr, ty: E, a: E, b: E| { let (h, zs) = t.cx.spine(ty); let Const(_, l) = t.cx.n(h) else { crate::fail!("dec", "no pair") }; let l = t.cx.ls(l); t.cx.call("PProd.mk", &l, &[zs[0], zs[1], a, b]) };
        let mut parts = vec![];
        if prop {
            let k = find(&format!("{name}.below.{}", show(con).rsplit('.').next()?))?;
            let (mut ty, mut zs, mut next) = (t.cx.const_type(k, ls), xs[..=np].to_vec(), [0, fields]);
            for _ in 0..=np { let Pi(_, b) = t.cx.n(ty) else { return None }; ty = b }
            ty = t.cx.inst(ty, &[&xs[..np], &[m]].concat());
            while let Pi(a, b) = t.cx.n(ty) {
                let y = if t.cx.head_const(a) == t.cx.head_const(below) { let a = t.cx.subst(a, &[m], &[motive]); t.cx.local(hole, a, 0) } else { let j = (t.cx.head(a) == m) as usize; next[j] += 1; *ys.get(next[j] - 1)? };
                zs.push(y);
                ty = t.cx.inst(b, &[y])
            }
            let k = t.cx.mk(Const(k, ls));
            parts.push((below, t.cx.apps(k, &zs)));
        }
        for (k, &ih) in ys[fields..].iter().enumerate().filter(|_| !prop) {
            let outer = below;
            let one = if fields + k + 1 == ys.len() { below } else { let zs = t.cx.spine(below).1; below = t.cx.quiet(|c| c.whnf(zs[1])); t.cx.quiet(|c| c.whnf(zs[0])) };
            let (zs, end) = t.cx.open_pis(one, base + 1 + ys.len() as u32, usize::MAX);
            let (x, h) = (t.cx.apps(ih, &zs), t.cx.local(if late { 0 } else { hole }, t.cx.spine(end).1[1], 0));
            let v = pair(t, end, x, h);
            parts.push((outer, if zs.is_empty() { v } else { return None }));
        }
        let v = match parts.pop() {
            None => { let Const(_, l) = t.cx.n(below) else { return None }; let l = t.cx.ls(l); t.cx.call("PUnit.unit", &l, &[]) }
            Some((_, v)) => parts.iter().rev().fold(v, |v, &(ty, x)| pair(t, ty, x, v)),
        };
        let mut b = t.cx.beta(g, &[v]);
        let (h, zs) = t.cx.spine(b);
        if let Const(k, l) = t.cx.n(h) { if show(k).ends_with("._f") { let v = t.cx.const_value(k, l)?; b = t.cx.beta(v, &zs) } }
        while prop {
            b = simplify(t, b);
            let (h, zs) = t.cx.spine(b);
            b = match t.cx.n(h) {
                Lam(..) if !zs.is_empty() => t.cx.beta(h, &zs),
                Const(k, l) if decl(k).matcher => inline(t, k, l, &zs, R::Inline)?,
                Const(k, l) if rule(k) == Some(R::Cases) => match Cases::of(t, k, l, R::Cases, &zs).and_then(|c| iota(t, &c)) { Some(r) => r, None => break },
                _ => break,
            }
        }
        // the step, down to where the hypotheses are taken
        if !late { b = settle(t, b, hole, base + 1 + ys.len() as u32)? }
        let b = t.cx.bind(Lam, &ys, b);
        let mut y = b;
        for node in nodes { if let Some(&n) = t.cx.binder.get(&node) { t.cx.binder.entry(y).or_insert(n); } let Lam(_, z) = t.cx.n(y) else { break }; y = z }
        minors.push(b);
    }
    let h = t.cx.mk(Const(rec, ls));
    Some(t.cx.apps(h, &[&xs[..=np], &minors, &xs[np + 1..np + 1 + n], &xs[np + 2 + n..]].concat()))
}
/// e without the locals of level 0.
pub fn filled(t: &mut Tr, e: E, level: u32) -> Option<E> {
    fn go(t: &mut Tr, e: E, seen: &mut Map<E, E>) -> E {
        if let Some(&r) = seen.get(&e) { return r }
        let r = match t.cx.n(e) { Local(0, a, _) => t.cx.local(1 << 29, a, 0), n => { let m = n.map(|x, _| go(t, x, seen)); t.cx.remk(e, m) } };
        seen.insert(e, r);
        r
    }
    let b = go(t, e, &mut Map::default());
    settle(t, b, 1 << 29, level)
}
/// A pair of a hypothesis and a hole, whose type moves with the case analysis, as the hypothesis alone.
fn narrow(t: &mut Tr, c: &mut Cases, hole: u32, level: u32) -> Option<()> {
    let j = c.extra.iter().position(|&x| t.cx.level(x) >= hole)?;
    let xs = t.cx.spine(c.extra[j]).1;
    if !t.cx.is(c.extra[j], "PProd.mk") || xs.len() != 4 || t.cx.level(xs[2]) >= hole || !matches!(t.cx.n(xs[3]), Local(..)) { return None }
    let f = t.cx.head(c.extra[j]);
    let redo = |t: &mut Tr, e: E, n: usize| -> Option<E> {
        let (mut nodes, mut ys, mut b) = (vec![], vec![], e);
        for k in 0..n { let (Lam(a, r) | Pi(a, r)) = t.cx.n(b) else { return None }; let y = t.cx.local(level + k as u32, a, 0); nodes.push(b); ys.push(y); b = t.cx.inst(r, &[y]) }
        let (Lam(a, r) | Pi(a, r)) = t.cx.n(b) else { return None };
        let w = t.cx.quiet(|c| c.whnf(a));
        let (g, zs) = t.cx.spine(w);
        if !t.cx.is(g, "PProd") { return None }
        let (x, h) = (t.cx.local(level + n as u32, zs[0], 0), t.cx.local(hole, zs[1], 0));
        let v = t.cx.apps(f, &[zs[0], zs[1], x, h]);
        let mut r = t.cx.inst(r, &[v]);
        nodes.push(b); ys.push(x);
        r = settle(t, r, hole, level + n as u32 + 1).or((t.cx.level(r) < hole).then_some(r))?;
        for k in (0..ys.len()).rev() { let (a, z) = (t.cx.local_type(ys[k]), t.cx.abstr(r, &[ys[k]])); r = t.cx.remk(nodes[k], if let Lam(..) = t.cx.n(nodes[k]) { Lam(a, z) } else { Pi(a, z) }) }
        Some(r)
    };
    let m = redo(t, c.motive, c.idx.len() + 1 + j)?;
    let ms = (0..c.minors.len()).map(|k| redo(t, c.minors[k], c.fields(k) + j)).collect::<Option<Vec<E>>>()?;
    (c.motive, c.minors, c.extra[j]) = (m, ms, xs[2]);
    Some(())
}
/// e without the locals at the level hole, by unfolding matchers and steps; level: free for new locals.
fn settle(t: &mut Tr, e: E, hole: u32, level: u32) -> Option<E> {
    let e = simplify(t, e);
    if t.cx.level(e) < hole { return Some(e) }
    deep();
    if let Lam(a, b) = t.cx.n(e) {
        if t.cx.level(a) >= hole { return None }
        let x = t.cx.local(level, a, 0);
        let b = t.cx.inst(b, &[x]);
        let b = settle(t, b, hole, level + 1)?;
        let b = t.cx.abstr(b, &[x]);
        return Some(t.cx.remk(e, Lam(a, b)));
    }
    let (h, xs) = t.cx.spine(e);
    match t.cx.n(h) {
        Lam(..) => { let b = t.cx.beta(h, &xs); settle(t, b, hole, level) }
        Let(_, v, b) if t.cx.level(v) >= hole => { let b = t.cx.inst(b, &[v]); let b = t.cx.beta(b, &xs); settle(t, b, hole, level) }
        Const(c, ls) => {
            let r = rule(c);
            if r == Some(R::Inline) || show(c).ends_with("._f") {
                let v = t.cx.const_value(c, ls)?;
                if decl(c).matcher { let n = env().binders(decl(c).ty).len(); if xs.len() < n { return None } rename(t, v, &mut vec![], n, &xs, &mut Set::default()) }
                let b = t.cx.beta(v, &xs);
                return settle(t, b, hole, level);
            }
            if r == Some(R::Cases) {
                let mut cs = Cases::of(t, c, ls, R::Cases, &xs)?;
                if let Some(b) = iota(t, &cs) { return settle(t, b, hole, level) }
                if inward(t, &mut cs) || narrow(t, &mut cs, hole, level).is_some() { let b = cs.term(t); return settle(t, b, hole, level) }
            }
            let ys = xs.iter().map(|&x| settle(t, x, hole, level)).collect::<Option<Vec<E>>>()?;
            Some(t.cx.apps(h, &ys))
        }
        _ => None,
    }
}
/// A proof that takes its last arguments apart at once, as a function: the motive is the signature's.
pub fn as_function(t: &mut Tr, s: &mut Slot) {
    let Body::Term(b) = s.body else { return };
    if let AN::Let(..) = t.l.o.n(b) { return }
    let (mut h, mut xs, mut mark) = (b, vec![], None);
    loop { match t.l.o.n(h) { AN::App(f, x) => { xs.push(t.l.o.n(x)); h = f } AN::Mark(k, x) => { mark = Some(k); h = x } _ => break } }
    let AN::Elim(x, ms, cs) = t.l.o.n(h) else { return };
    xs.push(t.l.o.n(x));
    let (ms, cs) = (t.l.o.lists[ms as usize].clone(), t.l.o.lists[cs as usize].clone());
    if xs.len() > s.binders.len() || xs.len() > 9 || !t.l.dec.elim.simple_types.contains(&h) || cs.is_empty() || ms.len() != 1 || !matches!(t.l.o.n(ms[0]), AN::Lam(_, b) if !matches!(t.l.o.n(b), AN::Lam(..))) { return }
    let free = t.l.o.variables(&[&ms[..], &cs].concat());
    let last = s.binders.iter().rev().zip(&xs).all(|(b, &x)| b.mode == Mode::Explicit && x == AN::Var(b.var) && !free.contains(&b.var));
    xs.reverse();
    if let Some(r) = as_clauses(t, s, h, &xs, &cs, &free) { s.body = Body::Term(r); return }
    if !last { return }
    let f = t.l.o.raw(&format!("c{}elim [ {} ]", xs.len(), vec!["$,"; cs.len()].join(" | ")), &cs);
    s.body = Body::Term(match mark { Some(k) => t.l.o.mk(AN::Mark(k, f)), None => f });
}

// A predicate's body as a plain statement (Foo-fold, Foo-unfold), and a structure of proofs from plain statements (Foo-intro)

static FOLDS: LazyLock<std::sync::RwLock<Map<level::ItemId, Option<Sh>>>> = LazyLock::new(Default::default);
fn every(sig: &Sig) -> Vec<bool> { sig.params.iter().map(|p| matches!(p.kind, PK::Type { .. })).collect() }
/// f holds in a signature: it needs no line.
fn stands<X>(t: &mut Tr, item: level::ItemId, f: impl FnOnce(&mut Tr) -> Option<X>) -> Option<X> {
    t.apart(|t| {
        (t.l.item, t.l.sites.frozen) = (item, true);
        let m = t.cx.mark();
        let r = f(t)?;
        let needs = t.cx.take(m);
        let items = t.items_of(needs);
        t.line(&items).is_empty().then_some(r)
    }).ok().flatten()
}
/// It stands behind the relation of a class, so its fold and unfold are at El and not at its record.
pub(crate) fn coded_fold(c: Name) -> bool { light(c) || matches!(show(c).rsplit('.').next().unwrap(), "Subset" | "SSubset" | "Mem" | "le" | "lt" | "Le" | "Lt" | "LE" | "LT" | "dvd" | "Dvd") }
fn fold_shape(t: &mut Tr, item: level::ItemId) -> Option<Sh> {
    if let Some(&r) = FOLDS.read().unwrap().get(&item) { return r }
    let (c, ls) = t.own(item);
    let r = if !matches!(decl(c).kind, Kind::Def(..)) || decl(c).proj.is_some() || crate::decl::open_by_mark(c) || !crate::base::all(c).is_empty() || crate::note::row(c).is_some() || t.open?.contains(&item) { None } else {
        stands(t, item, |t| {
            let sig = t.sig(item);
            if sig.res != Res::Pred || sig.broken { return None }
            let ty = t.cx.const_type(c, ls);
            let (xs, v) = (t.open_sig(ty, &sig).0, t.cx.const_value(c, ls)?);
            let b = t.cx.beta(v, &xs);
            let s = t.shape_of(b, Style::Native, false);
            if s == EL || t.shape(s) == Shape::Rec || !sig.form && !light(c) { return None }
            t.form_ty(s, b);
            Some(s)
        })
    };
    FOLDS.write().unwrap().insert(item, r);
    r
}
/// The predicate with a fold that p unfolds to, its shape and its body.
pub(crate) fn folded(t: &mut Tr, p: E, s: Sh) -> Option<(E, Sh, E)> {
    if t.l.dec.sure { return None }
    let mut q = p;
    for k in 0..12 {
        q = t.cx.quiet(|c| c.whnf_core(q));
        let (f, xs) = t.cx.spine(q);
        let Const(c, ls) = t.cx.n(f) else { return None };
        if !matches!(decl(c).kind, Kind::Def(..)) { return None }
        let v = t.cx.const_value(c, ls)?;
        let b = t.cx.beta(v, &xs);
        let u = level::resolve(&mut t.cx, c, ls);
        if !u.uniform && u.item != t.l.item && xs.len() == env().binders(decl(c).ty).len() {
            if let Some(s2) = fold_shape(t, u.item).filter(|&s| { let s = t.shape(s); !flat(s) && !matches!(s, Shape::Rec | Shape::Path | Shape::True | Shape::False) }) { return ((coded_fold(c) || k == 0 && q == p && s != EL) && t.soft(p, q)).then_some((q, s2, b)) }
        }
        q = b
    }
    None
}
fn fold_at(t: &mut Tr, q: E, part: &'static str, x: A) -> Option<A> {
    let (f, xs) = t.cx.spine(q);
    let Const(c, ls) = t.cx.n(f) else { unreachable!() };
    let k = t.site(q, part)?;
    let (u, sig) = t.use_sig(c, ls);
    let (g, ty) = (t.global(&u, part), t.cx.const_type(c, ls));
    let g = t.telescope(g, ty, &sig, &every(&sig), &xs, true).0;
    if !codes_ok(t, g) { return None }
    let r = t.l.o.app(g, x);
    Some(t.mark(k, r))
}
/// x, which proves p in the shape s, as a proof of the body of a predicate.
pub fn unfold_at(t: &mut Tr, x: A, s: Sh, p: E, want: fn(Shape) -> bool) -> Option<(A, Sh, E)> {
    let (q, s2, b) = folded(t, p, s)?;
    if !want(t.shape(s2)) { return None }
    let h = if coded_fold(t.cx.head_const(q)?) { t.to_el(x, s, p) } else { x };
    Some((fold_at(t, q, "unfold", h)?, s2, b))
}
/// e proves p by the body of the predicate.
fn fold(t: &mut Tr, e: E, p: E, s: Sh, want: impl Fn(Shape) -> bool) -> Option<A> {
    if !matches!(t.shape(s), Shape::El | Shape::Rec) || matches!(t.cx.n(p), Pi(..)) { return None }
    let (q, s2, b) = folded(t, p, s).filter(|f| want(t.shape(f.1)))?;
    t.site(q, "fold")?;
    let r = t.check(e, b, s2);
    let r = fold_at(t, q, "fold", r)?;
    Some(if coded_fold(t.cx.head_const(q)?) { t.coerce(r, EL, q, s, p) } else { r })
}
fn native_ctor(t: &mut Tr, c: Name, ls: Ls) -> Option<Sig> {
    let Kind::Ctor { ind: i, params, .. } = decl(c).kind else { return None };
    let (u, sig) = t.use_sig(c, ls);
    let (Res::Proof(r), false, true) = (sig.res, u.uniform, crate::base::all(i).is_empty() && ind(i)?.structure_like()) else { return None };
    if t.shape(r) != Shape::Rec { return None }
    let own = t.own(u.item).1;
    let (mut s, ty) = ((*sig).clone(), t.cx.const_type(c, own));
    let xs = t.cx.open_pis(ty, 1, s.params.len()).0;
    for k in params..xs.len() {
        let PK::Proof(_) = s.params[k].kind else { return None };
        let a = t.cx.local_type(xs[k]);
        s.params[k].kind = PK::Proof(t.shape_of(a, Style::Native, false));
    }
    if s.params.iter().zip(&sig.params).all(|(a, b)| a.kind == b.kind) { return None }
    s.takes = every(&s);
    let known = FOLDS.read().unwrap().get(&u.item).copied();
    let ok = known.unwrap_or_else(|| {
        let r = t.open.and_then(|_| stands(t, u.item, |t| { let xs = t.open_sig(ty, &s).0; t.binders(&xs, &s, &s.takes, false); Some(EL) }));
        FOLDS.write().unwrap().insert(u.item, r);
        r
    });
    ok.map(|_| s)
}
/// The slots beside a predicate or a constructor.
pub fn slots(t: &mut Tr, item: level::ItemId) -> Vec<Slot> {
    if t.open.is_none() { return vec![] }
    let (c, ls) = t.own(item);
    let ty = t.cx.const_type(c, ls);
    let f = t.cx.mk(Const(c, ls));
    let mut r = vec![];
    let mut put = |t: &mut Tr, name: String, binders: Vec<Binder>, e: E, p: E, s: Sh| {
        let (result, m) = (t.form_ty(s, p), t.cx.mark());
        t.l.forget_proofs();
        t.l.in_proof = true;
        let b = t.check(e, p, s);
        t.l.in_proof = false;
        let needs = t.cx.take(m);
        let items = t.items_of(needs);
        let unfolding = t.line(&items);
        t.l.dec.elim.missing = Some(Set::default());
        t.decompile(&name, e, p, s);
        r.push(Slot { name, lean: String::new(), kind: "thm", levels: level::level_params(item), binders, result, body: Body::Term(b), abbrev: false, instance: false, unfolding, mutual: 0 })
    };
    if let Kind::Ctor { ind: i, .. } = decl(c).kind {
        let Some(s) = native_ctor(t, c, ls) else { return r };
        let (xs, p) = t.open_sig(ty, &s);
        let (bs, e, Res::Proof(sh), u) = (t.binders(&xs, &s, &s.takes, false), t.cx.apps(f, &xs), s.res, t.use_sig(i, ls).0) else { unreachable!() };
        let name = t.name(u.item, "intro");
        put(t, name, bs, e, p, sh);
    } else if let Some(s) = fold_shape(t, item) {
        let sig = t.sig(item);
        let (xs, v) = (t.open_sig(ty, &sig).0, t.cx.const_value(c, ls).unwrap());
        let (q, b, bs) = (t.cx.apps(f, &xs), t.cx.beta(v, &xs), t.binders(&xs, &sig, &every(&sig), true));
        let sq = if coded_fold(c) { EL } else { t.sh(Shape::Rec) };
        for (part, from, sf, to, st) in [("fold", b, s, q, sq), ("unfold", q, sq, b, s)] {
            let h = t.cx.local(xs.len() as u32 + 1, from, proof_tag(sf));
            let (var, name) = (t.v(h, false), t.name(item, part));
            let mut bs = bs.clone();
            let mut n = String::from("h");
            while bs.iter().any(|b| b.name == n) { n.push('\'') }
            bs.push(Binder { mode: Mode::Explicit, name: n, var, ty: t.local_ty(h, false) });
            put(t, name, bs, h, to, st);
        }
    }
    r
}

// An equation of structures, from equations of their fields

/// The equations along which a proof by casts and rfl goes: proof, type and ends.
fn casts(t: &mut Tr, mut e: E) -> Option<Vec<[E; 4]>> {
    let mut r = vec![];
    for _ in 0..200 {
        e = simplify(t, e);
        let (f, xs) = t.cx.spine(e);
        match t.cx.n(f) {
            Lam(..) if !xs.is_empty() => e = t.cx.beta(f, &xs),
            Let(_, v, b) => { let b = t.cx.inst(b, &[v]); e = t.cx.beta(b, &xs) }
            Const(c, ls) => match show(c) {
                "Eq.refl" | "rfl" => return Some(r),
                "id" if xs.len() >= 2 => e = t.cx.beta(xs[1], &xs[2..]),
                "letFun" if xs.len() >= 4 => e = t.cx.beta(xs[3], &[&xs[2..3], &xs[4..]].concat()),
                "Eq.ndrec" | "Eq.rec" if xs.len() >= 6 => {
                    let l = t.cx.ls(ls);
                    let back = t.cx.call("Eq.symm", &l[1..], &[xs[0], xs[1], xs[4], xs[5]]);
                    let top = t.cx.above(&[e]);
                    let z = t.cx.local(top, xs[0], 0);
                    let mut m = t.cx.beta(xs[2], &[z]);
                    if show(c) == "Eq.rec" { m = t.cx.beta(m, &[xs[5]]) }
                    let mut ys = vec![];
                    for &x in &xs[6..] {
                        let Pi(a, b) = t.cx.n(m) else { return None };
                        let moves = mentions(t, a, &[z]) && { let (u, v) = (t.cx.subst(a, &[z], &xs[1..2]), t.cx.subst(a, &[z], &xs[4..5])); !t.soft(u, v) };
                        if moves && !t.cx.is_proof(x) { return None }
                        let y = if moves { let fam = t.cx.bind(Lam, &[z], a); t.cx.call("Eq.ndrec", &l, &[xs[0], xs[4], fam, x, xs[1], back]) } else { x };
                        ys.push(y);
                        m = t.cx.inst(b, &[x]);
                    }
                    r.push([xs[5], xs[0], xs[1], xs[4]]);
                    e = t.cx.beta(xs[3], &ys)
                }
                s => match rule(c) {
                    Some(R::Inline) if decl(c).matcher => e = inline(t, c, ls, &xs, R::Inline)?,
                    Some(how @ (R::Cases | R::RecOn | R::Rec)) => {
                        let cs = Cases::of(t, c, ls, how, &xs)?;
                        let w = cs.major_type(t);
                        if !ind(cs.ind)?.structure_like() || t.cx.is_prop(w) { return None }
                        let (h, ys) = t.cx.spine(cs.major);
                        let n = cs.fields(0);
                        let fs: Vec<E> = if t.cx.head_const(h) == Some(ind(cs.ind)?.ctors[0]) && ys.len() == cs.ps.len() + n { ys[cs.ps.len()..].to_vec() } else { (0..n).map(|i| t.cx.mk(Proj(cs.ind, i as u32, cs.major))).collect() };
                        e = t.cx.beta(cs.minors[0], &[&fs[..], &cs.extra].concat())
                    }
                    _ if s.ends_with(".congr_simp") => { let v = t.cx.const_value(c, ls)?; e = t.cx.beta(v, &xs) }
                    _ => return None,
                },
            },
            _ => return None,
        }
    }
    None
}
/// Before the rules of rewriting.
pub fn first(t: &mut Tr, e: E, p: E, s: Sh) -> Option<A> {
    let b = simplify(t, e);
    if b != e { return Some(t.check(b, p, s)) }
    ext(t, e, p, s).or_else(|| congruent(t, e, p, s))
}
/// The term of which a and b are the ends. zs: for each equation its local; ws: the proofs that move, with their locals.
fn between(t: &mut Tr, a: E, b: E, eqs: &[[E; 4]], zs: &[E], ws: &mut Vec<(E, E)>, top: u32) -> Option<E> {
    if a == b { return Some(a) }
    if t.cx.is_proof(a) {
        let (u, v) = (t.cx.infer(a), t.cx.infer(b));
        let (u, v) = (t.cx.head_beta(u), t.cx.head_beta(v));
        let ty = between(t, u, v, eqs, zs, &mut vec![], top)?;
        if !mentions(t, ty, zs) { return Some(a) }
        let w = t.cx.local(top + ws.len() as u32, ty, proof_tag(EL));
        ws.push((a, w));
        return Some(w);
    }
    if let Some(k) = eqs.iter().position(|q| q[2] == a && q[3] == b || q[2] == b && q[3] == a) { return Some(zs[k]) }
    let ((f, xs), (h, ys)) = (t.cx.spine(a), t.cx.spine(b));
    if let (Proj(s, i, x), Proj(_, j, y), true) = (t.cx.n(a), t.cx.n(b), xs.is_empty()) { if i != j { return None } let z = between(t, x, y, eqs, zs, ws, top)?; return Some(t.cx.mk(Proj(s, i, z))) }
    if xs.len() != ys.len() || xs.is_empty() { return None }
    let f = between(t, f, h, eqs, zs, ws, top)?;
    let xs = xs.iter().zip(&ys).map(|(&x, &y)| between(t, x, y, eqs, zs, ws, top)).collect::<Option<Vec<E>>>()?;
    Some(t.cx.apps(f, &xs))
}
/// f x h = f y h', by casts along x = y, as a path.
fn congruent(t: &mut Tr, e: E, p: E, s: Sh) -> Option<A> {
    if s != EL && t.shape(s) != Shape::Path || !t.cx.is(p, "Eq") || !matches!(t.cx.head_const(e).map(show), Some("Eq.rec" | "Eq.ndrec")) || t.cx.spine(e).1.len() < 7 { return None }
    let ys = t.cx.spine(p).1;
    if ys.len() != 3 { return None }
    let eqs: Vec<[E; 4]> = casts(t, e)?.into_iter().filter(|q| q[2] != q[3]).collect();
    let key = t.site(e, "ext")?;
    let (path, top, dim) = (t.sh(Shape::Path), t.cx.above(&[e, p]), t.l.o.new_var("i", 1 << 28));
    let zs: Vec<E> = eqs.iter().enumerate().map(|(k, q)| t.cx.local(top + k as u32, q[1], DATA)).collect();
    let mut ws = vec![];
    let (a, b) = (t.cx.head_beta(ys[1]), t.cx.head_beta(ys[2]));
    let line = between(t, a, b, &eqs, &zs, &mut ws, top + zs.len() as u32)?;
    if ws.is_empty() { return None }
    let (iv, mut by, mut lets, mut paths) = (t.l.o.var(dim), Map::default(), vec![], vec![]);
    for (k, q) in eqs.iter().enumerate() {
        if !mentions(t, line, &zs[k..=k]) { paths.push(NONE); continue }
        let l = [t.cx.sort_of(q[1])];
        let turned = !occurs(t, a, q[2]);
        let (x, y) = if turned { (q[3], q[2]) } else { (q[2], q[3]) };
        let h = if turned { t.cx.call("Eq.symm", &l, &[q[1], y, x, q[0]]) } else { q[0] };
        let (h, eq) = (simplify(t, h), t.cx.call("Eq", &l, &[q[1], x, y]));
        let r = t.check(h, eq, path);
        let mut r = shut(t, r, q[1], x, y);
        if !matches!(t.l.o.n(r), AN::Var(_)) {
            let z = t.cx.local(top + (zs.len() + ws.len() + k) as u32, eq, proof_tag(path));
            if let Some(&e) = env().ids.get("e") { t.l.hints.entry(z).or_insert(e); }
            let (v, ty) = (t.v(z, false), t.form_ty(path, eq));
            lets.push((v, ty, r));
            r = t.l.o.var(v)
        }
        by.insert(t.v(zs[k], false), t.l.o.app(r, iv));
        paths.push(r);
    }
    for &(h, w) in &ws {
        let (ty, u) = (t.cx.local_type(w), t.cx.infer(h));
        let mut xs = vec![g(t, "rw")];
        for k in 0..zs.len() { if mentions(t, ty, &zs[k..=k]) { let f = g(t, "back"); xs.push(t.l.o.apps(f, &[paths[k], iv])) } }
        xs.push(t.check(h, u, EL));
        let r = t.l.o.raw(&format!("c$g ({}) $", vec!["$,"; xs.len() - 2].join(", ")), &xs);
        by.insert(t.v(w, false), r);
    }
    let r = t.data_arg(line, ys[0]);
    let r = t.l.o.subst(r, &by, 0, &mut Map::default());
    let r = t.l.o.lam(dim, r);
    let r = t.mark(key, r);
    let r = lets.iter().rev().fold(r, |r, &(v, ty, x)| t.l.o.mk(AN::Let(v, ty, x, r)));
    Some(t.coerce(r, path, p, s, p))
}
/// The path r from x to y, which is not to compute.
fn shut(t: &mut Tr, r: A, a: E, x: E, y: E) -> A {
    if match t.l.o.n(head_a(t, r)) { AN::Var(_) => true, AN::Global(g, _) => !crate::dec::FIXED.iter().any(|f| f.0 == t.l.o.text(g)), _ => false } { return r }
    let (v, ty, l) = ([t.val(x), t.val(y)], t.ty(a), t.alev(a));
    t.at("Path-shut", &l, &[("{A", ty), ("{a", v[0]), ("{b", v[1]), ("", r)])
}
fn occurs(t: &Tr, e: E, x: E) -> bool {
    let (mut todo, mut seen) = (vec![e], Set::default());
    while let Some(e) = todo.pop() { if e == x { return true } if seen.insert(e) { t.cx.n(e).map(|y, _| { todo.push(y); y }); } }
    false
}
fn ext(t: &mut Tr, e: E, p: E, s: Sh) -> Option<A> {
    if s != EL && t.shape(s) != Shape::Path || !t.cx.is(p, "Eq") { return None }
    match t.cx.n(t.cx.head(e)) {
        Const(c, _) => if !(decl(c).matcher || matches!(rule(c), Some(R::Cases | R::RecOn | R::Rec)) || matches!(show(c), "Eq.ndrec" | "letFun" | "id") || show(c).ends_with(".congr_simp")) { return None },
        Lam(..) | Let(..) => {}
        _ => return None,
    }
    let ys = t.cx.spine(p).1;
    if ys.len() != 3 { return None }
    let w = t.cx.whnf_core(ys[0]);
    let con = *ind(t.cx.head_const(w)?).filter(|d| d.structure_like())?.ctors.first()?;
    if !ys[1..].iter().all(|&y| matches!(t.cx.n(t.cx.head(y)), Local(..) | Proj(..)) || t.cx.head_const(y).is_some_and(|k| k == con || decl(k).proj.is_some())) { return None }
    // the hypotheses that the proof names, where its casts tell too little
    let (mut said, mut todo, mut seen) = (vec![], vec![e], Set::default());
    while let Some(y) = todo.pop() { if t.cx.level(y) > 0 && seen.insert(y) { if let Local(_, a, _) = t.cx.n(y) { if t.cx.is(a, "Eq") || t.cx.is(a, "HEq") { said.push((y, t.cx.spine(a).1)) } } else { t.cx.n(y).map(|z, _| { todo.push(z); z }); } } }
    let own = (said.iter().any(|h| h.1.len() == 4) || ys[1..].iter().all(|&y| matches!(t.cx.n(y), Local(..)))).then(|| said.iter().filter(|h| h.1.len() == 3).map(|h| [h.0, h.1[0], h.1[1], h.1[2]]).collect());
    let ways: Vec<Vec<[E; 4]>> = [casts(t, e), own].into_iter().flatten().filter(|r| !r.is_empty()).collect();
    if ways.is_empty() { return None }
    let (key, top, path) = (t.site(e, "ext")?, t.cx.above(&[e, p]), t.sh(Shape::Path));
    let r = ways.iter().find_map(|eqs| attempt(|| record_path(t, ys[0], ys[1], ys[2], eqs, &said, top)).ok().flatten())?;
    let r = t.mark(key, r);
    Some(t.coerce(r, path, p, s, p))
}
/// The path from a to b in the structure w, field by field.
fn record_path(t: &mut Tr, w: E, from: E, to: E, eqs: &[[E; 4]], said: &[(E, Vec<E>)], top: u32) -> Option<A> {
    let (w, ys) = (t.cx.whnf_core(w), [w, from, to]);
    let Const(i, ils) = t.cx.n(t.cx.head(w)) else { return None };
    let d = ind(i)?;
    if !d.structure_like() || !crate::base::all(i).is_empty() && !crate::base::all(i).iter().any(|r| r.part == "fields") || t.cx.is_prop(w) { return None }
    let (u, con) = (t.use_sig(i, ils).0, d.ctors[0]);
    let sig = t.use_sig(con, ils).1;
    let n = sig.params.len() - d.params;
    if u.uniform || crate::base::made(u.item).is_some() { return None }
    let part = |t: &mut Tr, x: E, k: usize| { let (h, xs) = t.cx.spine(x); if t.cx.head_const(h) == Some(con) && xs.len() == d.params + n { xs[d.params + k] } else { t.cx.mk(Proj(i, k as u32, x)) } };
    let mut ty = t.cx.const_type(con, ils);
    for _ in 0..d.params { let Pi(_, b) = t.cx.n(ty) else { return None }; ty = b }
    let ps = t.cx.spine(w).1;
    let mut ty = t.cx.inst(ty, &ps);
    let (path, dim) = (t.sh(Shape::Path), t.l.o.new_var("i", 1 << 28));
    let iv = t.l.o.var(dim);
    let whole = matches!(t.cx.n(ys[1]), Local(..) | Proj(..));
    let (mut moved, mut lets, mut rows, mut left): (Vec<Option<A>>, Vec<(V, A, A)>, Vec<(String, A)>, Vec<E>) = Default::default();
    let (mut zs, mut over, other, third) = (vec![], vec![], t.l.o.new_var("j", (1 << 28) + 1), t.l.o.new_var("k", (1 << 28) + 2));
    let mut at: Vec<A> = vec![];
    for k in 0..n {
        let Pi(dom, b) = t.cx.n(ty) else { return None };
        ty = b;
        let free = t.cx.inst(dom, &zs);
        // the type of the field along the path
        let line = |t: &mut Tr, a: A, zs: &[E], at: &[A]| { let by = zs.iter().zip(at).map(|(&z, &y)| (t.v(z, false), y)).collect(); t.l.o.subst(a, &by, 0, &mut Map::default()) };
        let j = t.l.o.var(other);
        let named: Vec<usize> = (0..k).filter(|&j| moved[j].is_some() && loose_has(t, dom, (k - 1 - j) as u32)).collect();
        let (x, y, a) = (part(t, ys[1], k), part(t, ys[2], k), t.cx.inst(dom, &left));
        left.push(x);
        let label = crate::base::field_label(u.item, k);
        let mut went = None;
        if let PK::Proof(sh) = sig.params[d.params + k].kind {
            let mut h = if let Proj(..) = t.cx.n(x) { t.project(k as u32, ys[1], None).0 } else { t.check(x, a, sh) };
            zs.push(t.cx.local(top + (n + k) as u32, free, proof_tag(sh)));
            at.push(if named.is_empty() { h } else {
                let a = t.form_ty(sh, free);
                let (a, zero, y) = (line(t, a, &zs[..k], &at), t.l.o.mk(AN::Dim(0)), t.l.o.var(third));
                let a = t.l.o.subst(a, &[(other, y)].into_iter().collect(), 0, &mut Map::default());
                let l = t.l.o.list(&[zero, j, a, h]);
                t.l.o.mk(AN::Coe(third, l))
            });
            if named.is_empty() && whole && label != "1" { moved.push(None); continue }
            if named.iter().any(|j| over.contains(j)) {
                let a = t.form_ty(sh, free);
                let (a, zero) = (line(t, a, &zs[..k], &at), t.l.o.mk(AN::Dim(0)));
                let l = t.l.o.list(&[zero, iv, a, h]);
                h = t.l.o.mk(AN::Coe(other, l));
            } else if !named.is_empty() {
                let mut xs = vec![g(t, "rw")];
                for &j in &named { let f = g(t, "back"); xs.push(t.l.o.apps(f, &[moved[j].unwrap(), iv])) }
                xs.push(h);
                h = t.l.o.raw(&format!("c$g ({}) $", vec!["$,"; xs.len() - 2].join(", ")), &xs);
            }
            rows.push((label, h));
        } else if !named.is_empty() {
            let h = said.iter().find(|h| h.1.len() == 4 && t.soft(h.1[1], x) && t.soft(h.1[3], y))?.0;
            let (u, q, l) = (t.val(free), t.cx.local_type(h), t.alev(a));
            let u = line(t, u, &zs, &at);
            let r = [("", t.l.o.lam(other, u)), ("{a", t.val(x)), ("{b", t.val(y)), ("", t.check(h, q, EL))];
            let (r, v, any) = (t.at("HEq-over", &l, &r), t.l.o.new_var("e", (top + k as u32) * 2), g(t, "_"));
            lets.push((v, any, r));
            let r = t.l.o.var(v);
            rows.push((label, t.l.o.app(r, iv)));
            over.push(k);
            went = Some(r);
        } else if t.soft(x, y) {
            if !whole || label == "0" || label == "1" { let v = t.data_arg(x, a); rows.push((label, v)) }
        } else {
            let l = [t.cx.sort_of(a)];
            let (h, q) = (eqs.iter().find_map(|q| if t.soft(q[1], a) && t.soft(q[2], x) && t.soft(q[3], y) { Some(q[0]) } else if t.soft(q[1], a) && t.soft(q[2], y) && t.soft(q[3], x) { Some(t.cx.call("Eq.symm", &l, &[a, y, x, q[0]])) } else { None }), t.cx.call("Eq", &l, &[a, x, y]));
            let mut r = match h { Some(h) => { let h = simplify(t, h); t.check(h, q, path) } None => record_path(t, a, x, y, eqs, said, top + 2 * n as u32)? };
            r = shut(t, r, a, x, y);
            if !matches!(t.l.o.n(r), AN::Var(_)) {
                let z = t.cx.local(top + k as u32, q, proof_tag(path));
                if let Some(&e) = env().ids.get("e") { t.l.hints.entry(z).or_insert(e); }
                let (v, ty) = (t.v(z, false), t.form_ty(path, q));
                lets.push((v, ty, r));
                r = t.l.o.var(v)
            }
            rows.push((label, t.l.o.app(r, iv)));
            went = Some(r);
        }
        moved.push(went);
        if zs.len() == k { zs.push(t.cx.local(top + (n + k) as u32, free, DATA)); at.push(match went { Some(r) => t.l.o.app(r, j), None => t.data_arg(x, a) }) }
    }
    let xs: Vec<A> = rows.iter().map(|r| r.1).collect();
    let body = if rows.len() < n {
        let a = t.val(ys[1]);
        t.l.o.raw(&format!("crecord $ {{ {} }}", rows.iter().map(|r| format!("{} = $", r.0)).collect::<Vec<_>>().join(" ; ")), &[&[a], &xs[..]].concat())
    } else if n == 2 && rows[0].0 == "0" && rows[1].0 == "1" { t.l.o.tuple(&xs) } else { let ls: Vec<Sym> = rows.iter().map(|r| t.l.o.sym(&r.0)).collect(); let (ls, xs) = (t.l.o.list(&ls), t.l.o.list(&xs)); t.l.o.mk(AN::Record(ls, xs)) };
    let r = t.l.o.lam(dim, body);
    moved.iter().any(|m| m.is_some()).then(|| lets.iter().rev().fold(r, |r, &(v, ty, x)| t.l.o.mk(AN::Let(v, ty, x, r))))
}

// filter_upwards

/// x ∈ {y | p y} as p x, in premises and conclusions.
fn members(t: &mut Tr, e: E) -> E {
    if let Pi(a, b) = t.cx.n(e) { let (a, b) = (members(t, a), members(t, b)); return t.cx.remk(e, Pi(a, b)) }
    let xs = t.cx.spine(e).1;
    if t.cx.is(e, "Membership.mem") && xs.len() == 5 && t.cx.is(xs[3], "Set.ofPred") { let ys = t.cx.spine(xs[3]).1; if ys.len() == 2 { let r = t.cx.beta(ys[1], &xs[4..]); return members(t, r) } }
    e
}
fn upwards(t: &mut Tr, e: E, ls: Ls, xs: &[E]) -> Option<E> {
    if xs.len() != 6 { return None }
    let [p, q] = [xs[2], xs[3]].map(|s| {
        let ys = t.cx.spine(s).1;
        let (true, Some(Lam(a, b))) = (t.cx.is(s, "Set.ofPred"), ys.get(1).map(|&y| t.cx.n(y))) else { return None };
        let b = members(t, b);
        Some(t.cx.remk(ys[1], Lam(a, b)))
    });
    let mut h = xs[5];
    let last = t.cx.is(h, "Filter.univ_mem'");
    if last { h = *t.cx.spine(h).1.get(3)?; if t.cx.is(h, "id") { h = *t.cx.spine(h).1.get(1)? } }
    let c = find(if last { "Filter.Eventually.mono" } else { "Filter.Eventually.mp" }).filter(|&c| t.earlier(c))?;
    let said = t.cx.infer(xs[4]);
    if !show(t.cx.head_const(said)?).starts_with("Filter.Eventually") { return None }
    t.site(e, "upwards")?;
    let f = t.cx.mk(Const(c, ls));
    Some(t.cx.apps(f, &[xs[0], p?, q?, xs[1], xs[4], h]))
}
/// A proof that takes an argument apart at once, as clauses; a hypothesis of the induction is a call. xs: that argument, and those that the motive takes.
fn as_clauses(t: &mut Tr, s: &Slot, h: A, xs: &[AN], cs: &[A], free: &Set<V>) -> Option<A> {
    let at = xs.iter().map(|&x| s.binders.iter().position(|b| x == AN::Var(b.var) && !free.contains(&b.var))).collect::<Option<Vec<usize>>>()?;
    if (1..at.len()).any(|i| at[..i].contains(&at[i])) || s.binders[at[0]].mode == Mode::Inst { return None }
    let x = s.binders[at[0]].var;
    if s.binders.iter().enumerate().any(|(i, b)| !at.contains(&i) && free.contains(&b.var) && t.l.o.variables(&[b.ty]).contains(&x)) { return None }
    let own = t.cx.konst(level::item_const(t.l.item).0, &[]);
    let key = t.site(own, "clauses")?;
    let (mut out, mut cons, deep) = (vec![], vec![], t.l.o.depth(h) + 2);
    for &c in cs {
        let AN::Case(con, shape, mut b) = t.l.o.n(c) else { return None };
        let AN::Global(con, _) = t.l.o.n(con) else { return None };
        let (con, shape) = (t.l.o.text(con).to_string(), t.l.o.text(shape).to_string());
        let (mut fields, mut by) = (vec![], Map::default());
        for k in shape.chars() {
            let AN::Lam(v, r) = t.l.o.n(b) else { return None };
            b = r;
            if k != 'h' { fields.push(v); continue }
            let ws: Vec<V> = at[1..].iter().enumerate().map(|(j, &i)| t.l.o.new_var(&s.binders[i].name, deep + j as u32)).collect();
            let mut f = t.l.o.global(&s.name, "");
            for (i, q) in s.binders.iter().enumerate() {
                let y = match at.iter().position(|&j| j == i) { Some(0) => *fields.last()?, Some(j) => ws[j - 1], None => q.var };
                let y = t.l.o.var(y);
                let y = if at.contains(&i) && q.mode == Mode::Implicit { t.l.o.raw("ikeep$", &[y]) } else { y };
                f = t.l.o.named(f, q.mode, &q.name, y)
            }
            by.insert(v, t.l.o.lams(&ws, f));
        }
        let mut taken: Vec<Option<V>> = vec![];
        for &i in &at[1..] {
            if let (AN::Lam(v, r), true) = (t.l.o.n(bare(t, b)), taken.iter().all(|v| v.is_some())) { taken.push(Some(v)); b = r }
            else { if !t.l.o.inferable(b) { return None } let y = t.l.o.var(s.binders[i].var); b = t.l.o.app(b, y); taken.push(None) }
        }
        if unfolds(t, b, &by) { return None }
        let b = t.l.o.subst(b, &by, 0, &mut Map::default());
        let b = t.mark(key, b);
        let name = crate::note::pattern(t, &con).map_or(con.clone(), String::from);
        let p = if name.contains('◌') { name.replace('◌', " $ ").split_whitespace().collect::<Vec<_>>().join("\u{2}") } else { format!("{name}{}", "\u{2}$".repeat(fields.len())) };
        let (mut text, mut vs) = (String::from("\u{1}"), vec![]);
        for (i, q) in s.binders.iter().enumerate() {
            let w = match at.iter().position(|&j| j == i) {
                Some(0) => { vs.extend(&fields); if fields.is_empty() { p.clone() } else { format!("({p})") } }
                Some(j) if taken[j - 1].is_some() => { vs.push(taken[j - 1].unwrap()); "$".into() }
                _ => { text.push_str(&format!(" @{i}")); continue }
            };
            text.push_str(&match q.mode { Mode::Explicit => format!(" {w}"), Mode::Implicit => format!(" {{{}\u{2}=\u{2}{w}}}", q.name), Mode::Inst => format!(" ⦃{}\u{2}=\u{2}{w}⦄", q.name) });
        }
        let f = g(t, &text);
        out.push(t.l.o.case(f, &"x".repeat(vs.len()), &vs, b));
        cons.push(g(t, &format!("\u{3}{name}")));
    }
    let f = g(t, crate::clauses::CLAUSES);
    Some(t.l.o.elim(f, &cons, &out))
}

/// A cast along an equation of data, at a plain family (for Dec::sure; else the rules of rewriting have it).
fn transport(t: &mut Tr, e: E, c: Name, xs: &[E], p: E, s: Sh) -> Option<A> {
    let plain = |t: &Tr, mut h: E| { while t.cx.is(h, "id") { let ys = t.cx.spine(h).1; if ys.len() != 2 { break } h = ys[1] } h };
    let (ty, a, b, motive, h, m, n, back) = match show(c) {
        "Eq.ndrec" | "Eq.rec" if xs.len() >= 6 => (xs[0], xs[1], xs[4], xs[2], xs[5], xs[3], 6, false),
        "Eq.subst" if xs.len() >= 6 => (xs[0], xs[2], xs[3], xs[1], xs[4], xs[5], 6, false),
        k @ ("Eq.mp" | "Eq.mpr") if xs.len() >= 4 => {
            let h = plain(t, xs[2]);
            let ys = t.cx.spine(h).1;
            if !t.cx.is(h, "congrArg") || ys.len() != 6 { return None }
            (ys[0], ys[2], ys[3], ys[4], ys[5], xs[3], 4, k == "Eq.mpr")
        }
        _ => return None,
    };
    if t.cx.is_prop(ty) || matches!(t.cx.n(ty), Sort(l) if t.l.dec.sure || t.cx.is_zero(l)) { return None }
    let x = t.fresh(motive, ty, DATA, &[e, p]);
    let mut q = t.cx.beta(motive, &[x]);
    if show(c) == "Eq.rec" {
        let Lam(d, r) = t.cx.n(q) else { return None };
        if t.cx.loose(r) > 0 {
            if t.l.dec.sure { return None }
            let path = t.sh(Shape::Path);
            let w = t.fresh(q, d, proof_tag(path), &[e, p, x]);
            let q = t.cx.inst(r, &[w]);
            if !t.cx.is_prop(q) { return None }
            let (sq, l) = (t.shape_of(q, Style::Native, false), [t.cx.sort_of(ty)]);
            let (refl, eq) = (t.cx.call("Eq.refl", &l, &[ty, a]), t.cx.call("Eq", &l, &[ty, a, b]));
            let (qa, qb) = (t.cx.beta(motive, &[a, refl]), t.cx.beta(motive, &[b, h]));
            let (f, vs, ls) = (t.form_ty(sq, q), [t.v(x, false), t.v(w, false)], format!("{}, {}", t.alev(ty), t.form_lev(sq, q)));
            let r = [("{A", t.ty(ty)), ("{x", t.data_arg(a, ty)), ("", t.l.o.lams(&vs, f)), ("", t.check(m, qa, sq)), ("{y", t.data_arg(b, ty)), ("", t.check(h, eq, path))];
            let r = t.at("path_j", &ls, &r);
            let (r, s1, p1) = t.apply_proof(r, sq, qb, &xs[n..]);
            return Some(t.coerce(r, s1, p1, s, p));
        }
        q = r
    }
    if !t.cx.is_prop(q) { return None }
    let native = t.shape_of(q, Style::Native, false);
    let sq = if xs.len() == n && s != EL && suits(t, s, native) { s } else { native };
    let (from, to) = if back { (b, a) } else { (a, b) };
    let (qa, qb, l) = (t.cx.subst(q, &[x], &[from]), t.cx.subst(q, &[x], &[to]), [t.cx.sort_of(ty)]);
    let (eq, path) = (t.cx.call("Eq", &l, &[ty, a, b]), t.sh(Shape::Path));
    let (f, v, ls) = (t.form_ty(sq, q), t.v(x, false), format!("{}, {}", t.alev(ty), t.form_lev(sq, q)));
    let r = [("{A", t.ty(ty)), ("", t.l.o.lam(v, f)), ("{x", t.data_arg(a, ty)), ("{y", t.data_arg(b, ty)), ("", t.check(h, eq, path)), ("", t.check(m, qa, sq))];
    let r = t.at(if back { "subst⁻¹" } else { "subst" }, &ls, &r);
    let (r, s1, p1) = t.apply_proof(r, sq, qb, &xs[n..]);
    Some(t.coerce(r, s1, p1, s, p))
}
/// An equation of propositions as an iff, by Lean's lemmas of congruence (for Dec::sure).
fn as_iff(t: &mut Tr, e: E, fuel: u32) -> Option<E> {
    if fuel == 0 { return None }
    let e = t.cx.head_beta(e);
    let q = t.cx.quiet(|c| { let q = c.infer(e); c.whnf_core(q) });
    let qs = t.cx.spine(q).1;
    if !t.cx.is(q, "Eq") || qs.len() != 3 { return None }
    let (a, b) = (t.cx.head_beta(qs[1]), t.cx.head_beta(qs[2]));
    let by = |t: &mut Tr, n: &str, ls: &[L], xs: &[E]| find(n).filter(|&c| t.earlier(c)).map(|_| t.cx.call(n, ls, xs));
    if a == b { return by(t, "Iff.refl", &[], &[a]) }
    let (f, xs) = t.cx.spine(e);
    let Const(c, ls) = t.cx.n(f) else { return None };
    let side = |t: &mut Tr, h: E, k: usize| { let q = t.cx.quiet(|c| { let q = c.infer(h); c.whnf_core(q) }); t.cx.spine(q).1.get(k).map(|&x| t.cx.head_beta(x)) };
    let under = |t: &mut Tr, ty: E, h: E| { let l = t.cx.above(&[e]); let x = t.cx.local(l, ty, 0); let r = t.cx.beta(h, &[x]); let r = as_iff(t, r, fuel - 1)?; Some(t.cx.bind(Lam, &[x], r)) };
    match (show(c), xs.len()) {
        ("propext", 3) => return Some(xs[2]),
        ("id", 2) => return as_iff(t, xs[1], fuel - 1),
        ("Eq.symm", 4) => { let h = as_iff(t, xs[3], fuel - 1)?; return by(t, "Iff.symm", &[], &[b, a, h]) }
        ("Eq.trans", 6) => { let (h, k, m) = (as_iff(t, xs[4], fuel - 1)?, as_iff(t, xs[5], fuel - 1)?, t.cx.head_beta(xs[2])); return by(t, "Iff.trans", &[], &[a, m, b, h, k]) }
        ("Eq.rec" | "Eq.ndrec", 6) if matches!(t.cx.n(xs[0]), Sort(_)) => {
            let (m, h) = (side(t, xs[3], 2)?, as_iff(t, xs[3], fuel - 1)?);
            let k = congruence(t, m, b, &[[xs[1], xs[4], xs[5]]], fuel - 1)?;
            return by(t, "Iff.trans", &[], &[a, m, b, h, k]);
        }
        ("eq_true", 2) => return by(t, "iff_true_intro", &[], &xs),
        ("eq_false" | "eq_false'", 2) => return by(t, "iff_false_intro", &[], &xs),
        ("implies_congr", 6) if t.cx.is_prop(xs[0]) => { let (h, k) = (as_iff(t, xs[4], fuel - 1)?, as_iff(t, xs[5], fuel - 1)?); return by(t, "imp_congr", &[], &[xs[0], xs[2], xs[1], xs[3], h, k]) }
        ("forall_congr", 4) => { let (h, l) = (under(t, xs[0], xs[3])?, t.cx.ls(ls)); return by(t, "forall_congr'", &l, &[xs[0], xs[1], xs[2], h]) }
        ("congrArg" | "congrFun'" | "congrFun" | "congr", 6) => {
            // the equations at the leaves of the congruence
            let (mut leaves, mut todo) = (vec![], vec![e]);
            while let Some(h) = todo.pop() {
                let us = t.cx.spine(h).1;
                match (t.cx.head_const(h).map_or("", show), us.len()) { ("congrArg", 6) => leaves.push(us[5]), ("congrFun'" | "congrFun", 6) => todo.push(us[4]), ("congr", 6) => { todo.push(us[4]); leaves.push(us[5]) } _ => return None }
            }
            let leaves = leaves.iter().map(|&h| Some([side(t, h, 1)?, side(t, h, 2)?, h])).collect::<Option<Vec<_>>>()?;
            if let Some(r) = congruence(t, a, b, &leaves, fuel - 1) { return Some(r) }
            if show(c) != "congrArg" || matches!(t.cx.n(xs[0]), Sort(_) | Pi(..)) || t.cx.is_prop(xs[0]) { return None }
            let z = t.cx.lzero();
            let r = [("Eq.mp", a), ("Eq.mpr", b)].map(|(n, from)| { let l = t.cx.above(&[e]); let x = t.cx.local(l, from, 0); let r = t.cx.call(n, &[z], &[a, b, e, x]); t.cx.bind(Lam, &[x], r) });
            return Some(t.cx.call("Iff.intro", &[], &[a, b, r[0], r[1]]));
        }
        _ => {}
    }
    let Kind::Thm(v) = decl(c).kind else { return None };
    if env().size(v) > 400 { return None }
    let v = t.cx.const_value(c, ls)?;
    let v = t.cx.beta(v, &xs);
    as_iff(t, v, fuel - 1)
}
/// a ↔ b, where they differ at the sides of these equations.
fn congruence(t: &mut Tr, a: E, b: E, leaves: &[[E; 3]], fuel: u32) -> Option<E> {
    let (a, b) = (t.cx.head_beta(a), t.cx.head_beta(b));
    let by = |t: &mut Tr, n: &str, ls: &[L], xs: &[E]| find(n).filter(|&c| t.earlier(c)).map(|_| t.cx.call(n, ls, xs));
    if a == b { return by(t, "Iff.refl", &[], &[a]) }
    if let Some(l) = leaves.iter().find(|l| l[0] == a && l[1] == b) { return as_iff(t, l[2], fuel) }
    let family = |t: &mut Tr, name: &str, ty: E, p: E, q: E| {
        let l = t.cx.above(&[a, b]).max(t.cx.above(&leaves.concat()));
        let x = t.cx.local(l, ty, 0);
        let h = match leaves.iter().find(|l| l[0] == p && l[1] == q && t.cx.is(l[2], "funext")) {
            Some(l) => { let h = *t.cx.spine(l[2]).1.get(4)?; let h = t.cx.beta(h, &[x]); as_iff(t, h, fuel)? }
            None => { let (u, v) = (t.cx.beta(p, &[x]), t.cx.beta(q, &[x])); congruence(t, u, v, leaves, fuel)? }
        };
        let (h, l) = (t.cx.bind(Lam, &[x], h), t.cx.sort_of(ty));
        by(t, name, &[l], &[ty, p, q, h])
    };
    if let (Pi(x, y), Pi(u, v)) = (t.cx.n(a), t.cx.n(b)) {
        if t.cx.is_prop(x) && t.cx.loose(y) == 0 && t.cx.loose(v) == 0 { let (h, k) = (congruence(t, x, u, leaves, fuel)?, congruence(t, y, v, leaves, fuel)?); return by(t, "imp_congr", &[], &[x, y, u, v, h, k]) }
        if x != u { return None }
        let (p, q) = (t.cx.remk(a, Lam(x, y)), t.cx.remk(b, Lam(x, v)));
        return family(t, "forall_congr'", x, p, q);
    }
    let (ys, zs, name) = (t.cx.spine(a).1, t.cx.spine(b).1, show(t.cx.head_const(a)?));
    if t.cx.head_const(a) != t.cx.head_const(b) || ys.len() != zs.len() { return None }
    match (name, ys.len()) {
        ("Not", 1) => { let h = congruence(t, ys[0], zs[0], leaves, fuel)?; by(t, "not_congr", &[], &[ys[0], zs[0], h]) }
        ("And" | "Or" | "Iff", 2) => {
            let (h, k) = (congruence(t, ys[0], zs[0], leaves, fuel)?, congruence(t, ys[1], zs[1], leaves, fuel)?);
            if name != "Iff" { return by(t, if name == "And" { "and_congr" } else { "or_congr" }, &[], &[ys[0], zs[0], ys[1], zs[1], h, k]) }
            let back = [t.cx.call("Iff.symm", &[], &[ys[0], zs[0], h]), t.cx.call("Iff.symm", &[], &[ys[1], zs[1], k])];
            let r = [(a, &ys, &zs, back[0], k), (b, &zs, &ys, h, back[1])].map(|(from, ys, zs, h, k)| {
                let l = t.cx.above(&[a, b, h, k]);
                let x = t.cx.local(l, from, 0);
                let r = t.cx.call("Iff.trans", &[], &[ys[0], ys[1], zs[1], x, k]);
                let r = t.cx.call("Iff.trans", &[], &[zs[0], ys[0], zs[1], h, r]);
                t.cx.bind(Lam, &[x], r)
            });
            Some(t.cx.call("Iff.intro", &[], &[a, b, r[0], r[1]]))
        }
        ("Exists", 2) if ys[0] == zs[0] => family(t, "exists_congr", ys[0], ys[1], zs[1]),
        _ => None,
    }
}
/// A step along an equation of propositions, as one along an iff.
fn along_iff(t: &mut Tr, c: Name, xs: &[E]) -> Option<E> {
    if let ("Iff.of_eq" | "Eq.to_iff" | "iff_of_eq", 3..) = (show(c), xs.len()) { let i = as_iff(t, xs[2], 60)?; return Some(t.cx.apps(i, &xs[3..])) }
    if let ("Eq.rec" | "Eq.ndrec", 6.., true) = (show(c), xs.len(), matches!(xs.first().map(|&x| t.cx.n(x)), Some(Sort(l)) if t.cx.is_zero(l))) {
        let [a, b] = [xs[1], xs[4]].map(|x| { let m = t.cx.beta(xs[2], &[x]); if show(c) == "Eq.rec" { t.cx.beta(m, &xs[5..6]) } else { m } });
        if !t.cx.is_prop(a) { return None }
        let i = congruence(t, a, b, &[[xs[1], xs[4], xs[5]]], 60)?;
        let r = t.cx.call("Iff.mp", &[], &[a, b, i, xs[3]]);
        return Some(t.cx.apps(r, &xs[6..]));
    }
    let (h, k) = match show(c) { "of_eq_true" if xs.len() >= 2 => (xs[1], 2), "Eq.mp" | "Eq.mpr" if xs.len() >= 4 && t.cx.is_prop(xs[0]) => (xs[2], 3), _ => return None };
    let i = as_iff(t, h, 60)?;
    let r = if k == 2 { let (y, x) = (t.cx.konst(t.known.tru, &[]), t.cx.call("True.intro", &[], &[])); t.cx.call("Iff.mpr", &[], &[xs[0], y, i, x]) } else { t.cx.call(if show(c) == "Eq.mp" { "Iff.mp" } else { "Iff.mpr" }, &[], &[xs[0], xs[1], i]) };
    Some(t.cx.apps(r, &xs[k..]))
}
/// An unfold … in stands round one of these variables, where antt takes no recursive call.
pub fn unfolds(t: &Tr, b: A, by: &Map<V, A>) -> bool {
    let (mut todo, mut seen) = (vec![b], Set::default());
    while let Some(y) = todo.pop() {
        if y == NONE || !seen.insert(y) { continue }
        if let AN::Unfold(k, z) = t.l.o.n(y) { if k != OPT && t.l.o.variables(&[z]).iter().any(|v| by.contains_key(v)) { return true } }
        t.l.o.parts(t.l.o.n(y), |z| todo.push(z));
    }
    false
}

// fin_cases

/// The continuation of the noConfusion at the head of a minor premise, and the head and tail of the list.
fn confused(t: &mut Tr, minor: E, at: &[E]) -> Option<(E, Vec<E>, E, E)> {
    let b = t.cx.beta(minor, at);
    let (f, xs) = t.cx.spine(b);
    (t.cx.is(f, "List.cons.noConfusion") && xs.len() >= 8).then(|| (xs[7], xs[8..].to_vec(), xs[2], xs[3]))
}
/// Cases on a ∈ [x, y, …], by Or; for i : Fin n the motive, each value with its proof, and what the motive takes.
fn members_of(t: &mut Tr, e: E, c: &Cases) -> Option<Result<E, (E, Vec<(E, E)>, Vec<E>)>> {
    let (ty, a, ls) = (c.ps[0], c.ps[1], { let l = c.levels(t); t.cx.ls(l) });
    let (sort, mut top, mut c, mut steps) = (t.cx.sort_of(ty), t.cx.above(&[e]), c.clone(), vec![]);
    let (list, first) = (t.cx.call("List", &ls, &[ty]), c.major);
    let last = loop {
        if !is_refl(t, *c.extra.first()?) || steps.len() > 40 { return None }
        let any = t.cx.local(top, list, DATA);
        let Some((_, _, x, l)) = confused(t, c.minors[0], &[&[any], &c.extra[..]].concat()) else { break c.major };
        let (k, more, ..) = confused(t, c.minors[0], &[&[l], &c.extra[..]].concat())?;
        let (eq, mem, lsort) = (t.cx.call("Eq", &[sort], &[ty, x, a]), t.cx.call("List.Mem", &ls, &[ty, a, l]), t.cx.sort_of(list));
        let (q, h) = (t.cx.local(top, eq, 0), t.cx.local(top, mem, 0));
        top += 1;
        let r = [t.cx.call("heq_of_eq", &[sort], &[ty, x, a, q]), t.cx.call("HEq.refl", &[lsort], &[list, l]), t.cx.call("HEq.refl", &[sort], &[ty, x])];
        let b = t.cx.beta(k, &[&r[..2], &more].concat());
        let b = simplify(t, b);
        let (k, more, ..) = confused(t, c.minors[1], &[&[x, l, h], &c.extra[..]].concat())?;
        let next = t.cx.beta(k, &[&[r[2], r[1]], &more[..]].concat());
        let next = simplify(t, next);
        steps.push((x, l, q, b, h));
        let end = t.cx.quiet(|c| c.whnf(l));
        if t.cx.is(end, "List.nil") { break h }
        let (f, xs) = t.cx.spine(next);
        let Const(k, l) = t.cx.n(f) else { return None };
        // what cannot be may stand under False.elim
        let (k, l, xs) = if show(k) == "False.elim" { let (f, ys) = t.cx.spine(*xs.get(1)?); let Const(k, l) = t.cx.n(f) else { return None }; (k, l, ys) } else { (k, l, xs) };
        if show(k) != "List.Mem.casesOn" { return None }
        c = Cases::of(t, k, l, R::Cases, &xs)?;
        if c.major != h { return None }
    };
    let goal = t.cx.infer(e);
    let z = t.cx.lzero();
    let fin = t.cx.whnf_core(ty);
    if let (true, Local(..), Some(_)) = (t.cx.is(fin, "Fin"), t.cx.n(a), find("Fin.cases").filter(|&c| t.earlier(c) && find("Fin.elim0").is_some())) {
        let parts: Option<Vec<(E, E, Vec<E>)>> = steps.iter().map(|s| { let xs = t.cx.spine(s.3).1; (t.cx.is(s.3, "Eq.ndrec") && xs.len() >= 6 && xs[5] == s.2 && !mentions(t, xs[3], &[s.2])).then(|| (xs[2], xs[3], xs[6..].to_vec())) }).collect();
        if let Some(ps) = parts.filter(|ps| !ps.is_empty() && ps.iter().all(|p| p.0 == ps[0].0 && p.2 == ps[0].2)) {
            return Some(Err((ps[0].0, steps.iter().zip(&ps).map(|(s, p)| (s.0, p.1)).collect(), ps[0].2.clone())));
        }
    }
    for n in ["List.mem_cons", "List.not_mem_nil"] { find(n).filter(|&c| t.earlier(c))?; }
    let no = t.cx.call("List.not_mem_nil", &ls, &[ty, a, last]);
    let mut r = t.cx.call("False.elim", &[z], &[goal, no]);
    for k in (0..steps.len()).rev() {
        let (x, l, q, b, h) = steps[k];
        let lemma = t.cx.call("List.mem_cons", &ls, &[ty, x, l, a]);
        let iff = t.cx.infer(lemma);
        let sides = t.cx.spine(iff).1;
        let or = t.cx.spine(*sides.get(1)?).1;
        let w = t.cx.local(t.cx.level(q), or[0], 0);
        let back = t.cx.call("Eq.symm", &[sort], &[ty, a, x, w]);
        let b = t.cx.subst(b, &[q], &[back]);
        let u = t.cx.local(t.cx.level(q), or[1], 0);
        let rest = t.cx.subst(r, &[h], &[u]);
        let (b, rest) = (t.cx.bind(Lam, &[w], b), t.cx.bind(Lam, &[u], rest));
        let from = t.cx.call("Iff.mp", &[], &[sides[0], sides[1], lemma, if k == 0 { first } else { steps[k - 1].4 }]);
        r = t.cx.call("Or.elim", &[], &[or[0], or[1], goal, from, b, rest]);
    }
    Some(Ok(r))
}
/// A function on Fin n into the family q of the shape s, from a proof at each value.
fn fin_cases(t: &mut Tr, q: E, s: Sh, at: &[(E, E)]) -> Option<A> {
    let z = t.cx.lzero();
    let one = t.cx.lsucc(z);
    let num = |t: &mut Tr, k: usize| t.cx.nat(crate::big::Big::of(k as u32));
    let name = |t: &mut Tr, c: &str| { let l = t.cx.levels(&[one]); let u = t.use_sig(named(c), l).0; let n = t.name(u.item, "main"); g(t, &n) };
    let (n, f) = (at.len(), name(t, "Fin.cases"));
    let mut r = name(t, "Fin.elim0");
    r = { let (x, y) = (t.l.o.new_var("x", 1 << 28), r); let v = t.l.o.var(x); let b = t.l.o.raw("c$g $", &[y, v]); t.l.o.lam(x, b) };
    for k in (0..n).rev() {
        let w = t.cx.quiet(|c| c.whnf(at[k].0));
        let xs = t.cx.spine(w).1;
        let m = num(t, k);
        if !t.soft(*xs.get(1)?, m) { return None }
        // what Fin.succ … 0 computes
        let (mut y, lit) = ({ let (m, i) = (num(t, n - k), num(t, 0)); let h = xs[2]; t.cx.call("Fin.mk", &[], &[m, i, h]) }, n - k);
        for j in lit..n { let m = num(t, j); y = t.cx.call("Fin.succ", &[], &[m, y]) }
        if !t.soft(y, at[k].0) { return None }
        let goal = t.cx.beta(q, &[at[k].0]);
        let b = t.check(at[k].1, goal, s);
        r = t.l.o.raw("c$g $ $", &[f, b, r]);
    }
    Some(r)
}
/// λ x ys. cases on x, with ys bound in the cases, so that the goal is the motive.
fn inside(t: &mut Tr, e: E, p: E, s: Sh) -> Option<A> {
    let (Shape::Pi(None, rest), Pi(dom, cod)) = (t.shape(s), t.cx.n(p)) else { return None };
    let (mut xs, mut nodes, mut b, mut q, mut sh) = (vec![], vec![], e, p, s);
    while let (Lam(_, r), Pi(a, u), Shape::Pi(d, k)) = (t.cx.n(b), t.cx.n(q), t.shape(sh)) {
        let x = t.fresh(b, a, d.map_or(DATA, proof_tag), &[&[e, p], &xs[..]].concat());
        nodes.push(b); xs.push(x);
        (b, q, sh) = (t.cx.inst(r, &[x]), t.cx.inst(u, &[x]), k);
    }
    let b = simplify(t, b);
    let (f, ys) = t.cx.spine(b);
    let Const(c, ls) = t.cx.n(f) else { return None };
    if rule(c) != Some(R::Cases) { return None }
    let mut cs = Cases::of(t, c, ls, R::Cases, &ys)?;
    if let Some(d) = direct(t, &cs) { cs = d }
    // body, with v for x, under new binders for ys
    let again = |t: &mut Tr, body: E, v: E| {
        let (mut from, mut to) = (vec![xs[0]], vec![v]);
        for &y in &xs[1..] { let a = t.cx.subst(t.cx.local_type(y), &from, &to); let l = t.cx.above(&[&[body, b], &to[..], &xs[..]].concat()); let n = t.cx.local(l, a, 0); from.push(y); to.push(n) }
        let r = t.cx.subst(body, &from, &to);
        let r = t.cx.bind(Lam, &to[1..], r);
        let mut y = r;
        for node in &nodes[1..] { if let Some(&n) = t.cx.binder.get(node) { t.cx.binder.entry(y).or_insert(n); } let Lam(_, z) = t.cx.n(y) else { break }; y = z }
        r
    };
    let family = t.cx.remk(p, Lam(dom, cod));
    if show(cs.ind) == "List.Mem" && cs.ps[1] == xs[0] {
        let (whole, key) = (cs.term(t), t.site(e, "members")?);
        let Err((_, at, more)) = members_of(t, whole, &cs)? else { return None };
        let at: Vec<(E, E)> = at.iter().map(|&(v, h)| { let h = t.cx.beta(h, &more); (v, again(t, h, v)) }).collect();
        let r = fin_cases(t, family, rest, &at)?;
        return Some(t.mark(key, r));
    }
    let d = ind(cs.ind)?;
    if xs.len() < 2 || cs.major != xs[0] || !cs.idx.is_empty() || d.structure_like() || cs.extra == xs[1..] || cs.ps.iter().any(|&y| mentions(t, y, &xs)) || cs.minors.iter().any(|&y| mentions(t, y, &xs[..1])) { return None }
    let key = t.site(e, "inside")?;
    let (ils, top) = (cs.levels(t), t.cx.above(&[&[b], &xs[..]].concat()));
    for k in 0..cs.minors.len() {
        let (mut fs, mut m, mut names) = (vec![], cs.minors[k], vec![]);
        for j in 0..cs.fields(k) { let Lam(a, r) = t.cx.n(m) else { return None }; let y = t.cx.local(top + j as u32, a, 0); names.push(m); fs.push(y); m = t.cx.inst(r, &[y]) }
        let con = t.cx.mk(Const(d.ctors[k], ils));
        let v = t.cx.apps(con, &[&cs.ps[..], &fs].concat());
        let m = t.cx.beta(m, &cs.extra);
        let r = again(t, m, v);
        let r = t.cx.bind(Lam, &fs, r);
        let mut y = r;
        for node in &names { if let Some(&n) = t.cx.binder.get(node) { t.cx.binder.entry(y).or_insert(n); } let Lam(_, z) = t.cx.n(y) else { break }; y = z }
        cs.minors[k] = r;
    }
    (cs.motive, cs.extra) = (family, vec![]);
    let r = cs.term(t);
    let r = t.cx.abstr(r, &xs[..1]);
    let r = t.cx.remk(e, Lam(dom, r));
    let r = t.check(r, p, s);
    Some(t.mark(key, r))
}
/// Cases on n + k + 1 ≤ k, as the contradiction.
fn never_le(t: &mut Tr, c: &Cases, p: E) -> Option<E> {
    for n in ["Nat.not_succ_le_zero", "Nat.le_of_succ_le_succ"] { find(n).filter(|&k| t.earlier(k))?; }
    let down = |t: &mut Tr, e: E| { let w = t.cx.quiet(|c| c.whnf(e)); match t.cx.n(w) {
        Nat(k) => { let k: u32 = t.cx.nats[k as usize].to_string().parse().ok()?; Some((k > 0).then(|| t.cx.nat(crate::big::Big::of(k - 1)))) }
        _ if t.cx.is(w, "Nat.zero") => Some(None),
        _ if t.cx.is(w, "Nat.succ") => Some(t.cx.spine(w).1.first().copied()),
        _ => None,
    } };
    let (mut a, mut b, mut h) = (c.ps[0], c.idx[0], c.major);
    for _ in 0..8 {
        let n = down(t, a)??;
        let Some(m) = down(t, b)? else { let (no, z) = (t.cx.call("Nat.not_succ_le_zero", &[], &[n, h]), t.cx.lzero()); return Some(t.cx.call("False.elim", &[z], &[p, no])) };
        h = t.cx.call("Nat.le_of_succ_le_succ", &[], &[n, m, h]);
        (a, b) = (n, m)
    }
    None
}
/// Cases on ⇓ g, with ⇑ (⇓ g) for g in the equations that the motive takes, so that none of them crosses the box.
fn unboxed(t: &mut Tr, c: &Cases) -> Option<E> {
    fn go(t: &mut Tr, e: E, b: crate::kernel::Boxed, seen: &mut Map<E, E>) -> E {
        if let Some(&r) = seen.get(&e) { return r }
        deep();
        let (f, xs) = t.cx.spine(e);
        let inner = |t: &mut Tr, x: E| { let (h, ys) = t.cx.spine(x); match t.cx.n(h) { Const(k, l) if k == b.wrap && ys.len() == b.n + 1 => { let v = t.cx.const_value(b.ty, l).unwrap(); Some((t.cx.beta(v, &ys[..b.n]), ys[b.n], t.cx.apps(h, &ys[..b.n]))) } _ => None } };
        let r = match (t.cx.n(f), xs.len()) {
            (Const(k, _), 2) if k == t.known.id && t.cx.is(xs[1], "HEq.refl") => go(t, xs[1], b, seen),
            (Const(k, l), n) if matches!((show(k), n), ("HEq", 4) | ("HEq.refl", 2) | ("eq_of_heq", 4)) && inner(t, xs[1]).is_some() => {
                let ((ty, y, wrap), l) = (inner(t, xs[1]).unwrap(), t.cx.ls(l));
                match (show(k), xs.get(2).and_then(|&z| inner(t, z))) {
                    ("HEq", None) => t.cx.apps(f, &[ty, y, xs[2], xs[3]]),
                    ("HEq.refl", _) => t.cx.apps(f, &[ty, y]),
                    ("eq_of_heq", Some((_, z, _))) => { let h = t.cx.apps(f, &[ty, y, z, xs[3]]); t.cx.call("congrArg", &[l[0], l[0]], &[ty, xs[0], y, z, wrap, h]) }
                    _ => e,
                }
            }
            _ => { let m = t.cx.n(e).map(|x, _| go(t, x, b, seen)); t.cx.remk(e, m) }
        };
        seen.insert(e, r);
        r
    }
    let (u, ys) = t.cx.spine(c.major);
    let extra: Vec<E> = c.extra.iter().map(|&x| if t.cx.is(x, "id") { *t.cx.spine(x).1.last().unwrap() } else { x }).collect();
    if let Some(b) = extra.iter().find_map(|&x| { let y = *t.cx.spine(x).1.get(1)?; crate::kernel::boxed(t.cx.head_const(y)?).filter(|b| t.cx.is(x, "HEq.refl") && t.cx.head_const(y) == Some(b.wrap) && t.cx.spine(y).1.get(b.n) == Some(&c.major)) }) {
        let mut r = c.clone();
        for x in r.minors.iter_mut().chain(&mut r.extra).chain([&mut r.motive]) { *x = go(t, *x, b, &mut Map::default()) }
        return Some(r.term(t));
    }
    let Const(k, l) = t.cx.n(u) else { return None };
    let b = crate::kernel::boxed(k).filter(|b| b.unwrap == k && ys.len() == b.n + 1 && matches!(t.cx.n(ys[b.n]), Local(..)))?;
    if !extra.iter().any(|&x| t.cx.is(x, "HEq.refl") && t.cx.spine(x).1.get(1) == Some(&ys[b.n])) { return None }
    let f = t.cx.mk(Const(b.wrap, l));
    let v = t.cx.apps(f, &[&ys[..b.n], &[c.major]].concat());
    let mut r = c.clone();
    for x in r.minors.iter_mut().chain(&mut r.extra).chain([&mut r.motive]) { let y = t.cx.subst(*x, &ys[b.n..], &[v]); *x = go(t, y, b, &mut Map::default()) }
    Some(r.term(t))
}
