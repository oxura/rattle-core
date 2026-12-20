// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The translation of terms: val, ty and code for data, check and infer for proofs.
use crate::env::*;
use crate::fail;
use crate::inst::Site;
use crate::kernel::T;
use crate::level::{self, ItemId, Use};
use crate::base::{field_label, item_name};
use crate::out::*;
use crate::sig::*;
use crate::stated::Has;
use crate::term::{N::*, *};
use crate::util::*;
use std::sync::Arc;

pub const DATA: u32 = 0;
pub const UNBUNDLED: u32 = 1;
pub fn proof_tag(s: Sh) -> u32 { s + 2 }

#[derive(Clone, Default)]
pub struct Known { pub eq: Name, pub and: Name, pub iff: Name, pub or: Name, pub not: Name, pub exists: Name, pub tru: Name, pub fals: Name,
    pub ne: Name, pub ge: Name, pub gt: Name, pub id: Name, pub nat: Name, pub refl: Name, pub rfl: Name, pub and_intro: Name, pub iff_intro: Name, pub let_fun: Name, pub ndrec: Name }
/// A stated type is left out if it is so few unfoldings away from the type that antt will meet.
const NEAR: usize = 8;
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Want { Val, Ty, Code }

/// What one declaration's translation keeps.
#[derive(Default)]
pub struct State {
    pub o: Out,
    pub vars: Map<(E, bool), V>,
    pub hints: Map<E, Name>,
    pub data: Map<(E, Want, bool), (A, T)>,
    pub inferred: Map<E, (A, Sh, E, T)>,
    checked: Map<(E, E, Sh), (A, T)>,
    forms: Map<(E, Sh, bool), (A, T)>,
    projected: Map<(E, E, u32, bool), ((A, E, Option<Sh>), T)>,
    pub in_proof: bool,
    /// In the body of a sealed definition, which has an unfolding line.
    pub shut_body: bool,
    /// What the statements of hoisted proofs need.
    pub sig_extra: Vec<T>,
    pub hoisted: Map<(A, E), A>,
    /// The parts of items that the text names.
    pub used: Set<(ItemId, &'static str)>,
    /// Slots made on the way.
    pub aux: Vec<Slot>,
    /// Lemmas for proofs of classes.
    pub found: Vec<Slot>,
    pub item: ItemId,
    pub paths: crate::paths::Memo,
    pub dims: Map<u32, V>,
    pub split: crate::split::Split,
    pub calls: crate::wrap::Calls,
    /// The variable of λ x _ _. x
    pub any: Option<V>,
    pub types: crate::stated::Types,
    pub dec: crate::dec::Dec,
    /// The decompiled proofs, by slot.
    pub rterms: Map<String, A>,
    /// What they unfold.
    pub rlines: Map<String, Vec<String>>,
    /// Other decompiled proofs with their lines: the shortest text is taken.
    pub ralts: Map<String, Vec<(A, Vec<String>)>>,
    pub sites: crate::inst::Sites,
    pub rec: crate::rec::Memo,
    other: Option<Box<State>>,
}
impl State {
    /// What is kept of translated terms changes place with another set.
    pub fn swap_memo(&mut self) {
        let mut o = self.other.take().unwrap_or_default();
        std::mem::swap(&mut self.data, &mut o.data); std::mem::swap(&mut self.forms, &mut o.forms); std::mem::swap(&mut self.projected, &mut o.projected);
        std::mem::swap(&mut self.inferred, &mut o.inferred); std::mem::swap(&mut self.checked, &mut o.checked); std::mem::swap(&mut self.paths, &mut o.paths);
        self.other = Some(o);
    }
    /// Drops the lemmas from the k-th on, and all that is kept of terms that name them.
    pub fn give_up(&mut self, k: usize) {
        if self.aux.len() <= k { return }
        let names: Vec<String> = self.aux.drain(k..).map(|s| s.name).collect();
        let gone = self.o.retire(&names);
        let keep = |a: A| a == NONE || !gone[a as usize];
        self.hoisted.retain(|_, h| keep(*h));
        self.dec.elim.later.retain(|x| !names.contains(&x.0));
        self.split.steps.retain(|_, x| keep(x.0)); self.split.closed.retain(|_, x| keep(x.0));
        for _ in 0..2 {
            self.data.retain(|_, x| keep(x.0)); self.forms.retain(|_, x| keep(x.0)); self.projected.retain(|_, x| keep(x.0.0));
            self.inferred.retain(|_, x| keep(x.0)); self.checked.retain(|_, x| keep(x.0)); self.paths.retain(keep);
            self.swap_memo();
        }
    }
    /// Before a second translation of data.
    pub fn forget_data(&mut self) { self.data.retain(|k, _| k.2); self.forms.retain(|k, _| k.2); self.projected.retain(|k, _| k.3) }
    /// Before a second translation of a proof.
    pub fn forget_proofs(&mut self) {
        self.data.retain(|k, _| !k.2); self.forms.retain(|k, _| !k.2); self.projected.retain(|k, _| !k.3);
        self.inferred.clear(); self.checked.clear(); self.split.steps.clear(); self.split.closed.clear(); self.paths.forget();
    }
}
pub struct Tr {
    pub cx: Cx,
    pub l: State,
    pub shapes: Shapes,
    pub known: Known,
    pub uses: Map<(Name, Ls), (Use, Arc<Sig>)>,
    sorts: Map<(Name, Ls), Option<L>>,
    pub congrs: Map<Name, Option<std::rc::Rc<crate::lines::Congr>>>,
    pub may_form: Map<(Name, Ls), Vec<(usize, usize)>>,
    pub formed: Map<(Name, Ls, Vec<(usize, Sh)>), Arc<Sig>>,
    /// In the second pass: the definitions that unfold everywhere.
    pub open: Option<&'static Set<ItemId>>,
}

impl Tr {
    pub fn new() -> Tr {
        let f = |s: &str| find(s).unwrap_or(u32::MAX);
        Tr { cx: Cx::default(), l: State::default(), shapes: Shapes::default(), uses: Map::default(), sorts: Map::default(), congrs: Map::default(), may_form: Map::default(), formed: Map::default(), open: None,
            known: Known { eq: f("Eq"), and: f("And"), iff: f("Iff"), or: f("Or"), not: f("Not"), exists: f("Exists"), tru: f("True"), fals: f("False"),
                ne: f("Ne"), ge: f("GE.ge"), gt: f("GT.gt"), id: f("id"), nat: f("Nat"), refl: f("Eq.refl"), rfl: f("rfl"), and_intro: f("And.intro"), iff_intro: f("Iff.intro"), let_fun: f("letFun"), ndrec: f("Eq.ndrec") } }
    }
    /// Runs f on the thread's second Tr: what all threads share is computed there, so that the first goes the same way whoever computes it.
    pub fn aside<R>(&mut self, f: impl FnOnce(&mut Tr) -> R) -> Result<R, Fail> {
        if self.cx.side { return self.apart(f) }
        thread_local!(static SIDE: std::cell::Cell<Option<Box<Tr>>> = Default::default());
        let mut t = SIDE.take().filter(|t| t.cx.nodes.len() < 8_000_000).unwrap_or_else(|| Box::new(Tr::new()));
        t.cx.side = true;
        (t.cx.k.limit, t.cx.k.minimize) = (self.cx.k.limit, self.cx.k.minimize);
        let r = t.apart(f);
        SIDE.set(Some(t));
        r
    }
    /// Runs f with a declaration's state of its own.
    pub fn apart<R>(&mut self, f: impl FnOnce(&mut Tr) -> R) -> Result<R, Fail> {
        let saved = std::mem::take(&mut self.l);
        let (trail, steps) = (std::mem::take(&mut self.cx.k.trail), std::mem::take(&mut self.cx.k.steps));
        let flags = (self.cx.k.mode, self.cx.k.eager, self.cx.k.proofs);
        let r = attempt(|| f(self));
        (self.cx.k.mode, self.cx.k.eager, self.cx.k.proofs) = flags;
        self.l = saved;
        (self.cx.k.trail, self.cx.k.steps) = (trail, steps);
        r
    }
    pub fn name(&mut self, item: ItemId, part: &'static str) -> String { self.l.used.insert((item, part)); item_name(item, part) }
    pub fn global(&mut self, u: &Use, part: &'static str) -> A {
        let (n, k) = (self.name(u.item, part), if part == "main" { 0 } else { level::plain(level::item_mask(u.item).0).len() });
        let ls: Vec<&str> = u.alevels.split(", ").collect();
        self.l.o.global(&n, &ls[..ls.len() - k].join(", "))
    }
    pub fn base(&mut self, name: &str, levels: &str, xs: &[A]) -> A {
        if self.l.dec.on { if let Some(r) = crate::dec_elim::short(self, name, levels, xs) { return r } }
        if let Some(h) = HEADS.iter().find(|h| h.0 == name).filter(|_| self.l.in_proof && self.cheap()) {
            if h.2.is_empty() { return self.l.o.call(h.1, levels, xs) }
            let f = self.l.o.global(h.1, levels);
            let f = self.l.o.named(f, Mode::Implicit, h.2, xs[0]);
            return self.l.o.apps(f, &xs[1..]);
        }
        self.short(name, levels, xs).unwrap_or_else(|| self.l.o.call(name, levels, xs))
    }

    // Variables
    pub fn v(&mut self, x: E, code: bool) -> V {
        if let Some(&v) = self.l.vars.get(&(x, code)) { return v }
        let h = self.l.hints.get(&x).map_or("x", |&n| show(n));
        let h = if h.is_empty() || h.starts_with('_') || h == "[anonymous]" { if self.cx.tag(x) > 1 { "h" } else { "x" } } else { h };
        let v = self.l.o.new_var(&if code { crate::names::code_of(h) } else { h.to_string() }, self.cx.level(x) * 2 + code as u32);
        self.l.vars.insert((x, code), v);
        v
    }
    pub fn var(&mut self, x: E, code: bool) -> A { let v = self.v(x, code); self.l.o.var(v) }
    /// A local for the binder of node b, above the terms es.
    pub fn fresh(&mut self, b: E, ty: E, tag: u32, es: &[E]) -> E {
        let l = self.cx.above(es).max(self.cx.level(ty) + 1);
        self.named_local(b, l, ty, tag)
    }
    /// Binders of different names have different variables.
    fn named_local(&mut self, b: E, l: u32, ty: E, tag: u32) -> E {
        let n = self.cx.binder_name(b);
        let more = match n { Some(n) if tag != UNBUNDLED => show(n).bytes().take_while(|&b| b != b'.').fold(0u32, |h, b| h.wrapping_mul(31).wrapping_add(b as u32)) % 4093 + 1 << 20, _ => 0 };
        let x = self.cx.local(l, ty, tag | more);
        if let Some(n) = n { self.l.hints.entry(x).or_insert(n); }
        x
    }
    /// As fresh, and above the variables of t.
    pub fn fresh_over(&mut self, b: E, ty: E, tag: u32, es: &[E], t: A) -> E {
        let l = self.cx.above(es).max(self.cx.level(ty) + 1).max(self.l.o.depth(t) / 2 + 1);
        self.named_local(b, l, ty, tag)
    }
    /// The tag of a first-class variable of this type.
    pub fn first_tag(&mut self, ty: E) -> u32 { if self.cx.is_prop(ty) { proof_tag(EL) } else { DATA } }

    // Levels
    /// The level of ty t.
    pub fn alev(&mut self, t: E) -> String {
        let l = self.cx.sort_of(t);
        if self.cx.is_zero(l) { "0".into() } else { level::alevel(&mut self.cx, l) }
    }
    /// The level of form_ty s p.
    pub fn form_lev(&mut self, s: Sh, p: E) -> String { match self.form_sort(s, p) { None => "0".into(), Some(l) => level::alevel(&mut self.cx, l) } }
    /// The Sort of form_ty s p, if something of data stands in it.
    pub fn form_sort(&mut self, s: Sh, p: E) -> Option<L> {
        fn go(t: &mut Tr, s: Sh, p: E, acc: &mut Vec<L>) {
            let s = t.shape(s);
            if s == Shape::Rec { acc.extend(t.record_sort(p)); return }
            if s == Shape::Var { let l = t.plain_sort(t.cx.head(p)); acc.push(l); return }
            if matches!(s, Shape::El | Shape::True | Shape::False) { return }
            let p = t.view(p);
            let xs = t.cx.spine(p).1;
            let data = |t: &mut Tr, a: E, acc: &mut Vec<L>| { let l = t.cx.sort_of(a); if !t.cx.is_zero(l) { acc.push(l) } };
            match s {
                Shape::Pi(d, c) => {
                    let Pi(a, b) = t.cx.n(p) else { unreachable!() };
                    match d { Some(d) => go(t, d, a, acc), None => data(t, a, acc) }
                    let x = t.fresh(p, a, d.map_or(DATA, proof_tag), &[p]);
                    let b = t.cx.inst(b, &[x]);
                    go(t, c, b, acc)
                }
                Shape::Path => data(t, xs[0], acc),
                Shape::And(a, b) | Shape::Iff(a, b) | Shape::Or(a, b) => { go(t, a, xs[0], acc); go(t, b, xs[1], acc) }
                Shape::Not(a) => go(t, a, xs[0], acc),
                Shape::Ex(b) => { data(t, xs[0], acc); let (_, q) = t.ex_body(&xs); go(t, b, q, acc) }
                _ => {}
            }
        }
        let mut acc = vec![];
        go(self, s, p, &mut acc);
        acc.into_iter().reduce(|a, b| self.cx.lmk(LN::Max(a, b)))
    }
    /// The Sort of the record of a structure of proofs, if it is above Type 0.
    pub fn record_sort(&mut self, p: E) -> Option<L> {
        let p = self.unalias(p);
        let Const(c, ls) = self.cx.n(self.cx.head(p)) else { return None };
        let Kind::Ind(i) = &decl(c).kind else { return None };
        if !i.structure_like() || !crate::base::all(c).is_empty() { return None }
        if let Some(&r) = self.sorts.get(&(c, ls)) { return r }
        let t = self.cx.const_type(i.ctors[0], ls);
        let xs = self.cx.open_pis(t, 1, usize::MAX).0;
        let mut r = None;
        if xs[i.params..].iter().all(|&x| { let a = self.cx.local_type(x); self.cx.is_prop(a) }) {
            for &x in &xs[i.params..] {
                let a = self.cx.local_type(x);
                let s = self.strict_shape(a);
                if let Some(l) = self.form_sort(s, a) { r = Some(r.map_or(l, |k| self.cx.lmk(LN::Max(k, l)))) }
            }
        }
        self.sorts.insert((c, ls), r);
        r
    }
    pub fn ex_body(&mut self, xs: &[E]) -> (E, E) {
        let tag = self.first_tag(xs[0]);
        let x = self.fresh(xs[1], xs[0], tag, xs);
        (x, self.cx.beta(xs[1], &[x]))
    }

    // Obligations
    /// A term of the type 'from' stands where 'to' is wanted. For a proof both are read as El.
    pub fn conv(&mut self, term: A, from: E, to: E, proof: bool) -> A {
        if from == to { return term }
        let m = self.cx.mark();
        if !self.cx.defeq(from, to) { fail!("conv", "{} ≟ {}", self.cx.show(from, 4), self.cx.show(to, 4)) }
        let t = self.cx.take(m);
        if self.cx.is_hard(t) {
            if proof && self.l.dec.on && !self.l.dec.sure { if let Some(r) = self.cast_by_rfl(term, from, to) { return r } }
            return crate::paths::cast(self, term, from, to, proof, t)
        }
        if proof { if let Some(r) = self.opened(term, t) { return r } }
        self.cx.push(t);
        if proof && self.l.in_proof && self.counts(t, from, to) { if let Some(r) = crate::paths::over_numerals(self, term, from, to) { return r } }
        term
    }
    /// Equal with no hard step; the trace is pushed if so.
    pub fn soft(&mut self, a: E, b: E) -> bool {
        if a == b { return true }
        let m = self.cx.mark();
        if !self.cx.defeq(a, b) { return false }
        let t = self.cx.take(m);
        if self.cx.is_hard(t) { return false }
        self.cx.push(t);
        true
    }
    /// f : t, as a function.
    pub fn as_pi(&mut self, f: A, t: E, proof: bool) -> (A, E, E) {
        if let Pi(a, b) = self.cx.n(t) { return (f, a, b) }
        let m = self.cx.mark();
        let (a, b) = self.cx.ensure_pi(t);
        let tr = self.cx.take(m);
        if self.cx.is_hard(tr) {
            let (g, w) = crate::paths::cast_whnf(self, f, t, proof);
            let Pi(a, b) = self.cx.n(w) else { fail!("paths", "no function: {}", self.cx.show(w, 3)) };
            return (g, a, b);
        }
        if proof { if let Some(r) = self.opened(f, tr) { return (r, a, b) } }
        self.cx.push(tr);
        (f, a, b)
    }
    pub fn as_whnf(&mut self, x: A, t: E, proof: bool) -> (A, E) {
        let m = self.cx.mark();
        let w = self.cx.whnf(t);
        let tr = self.cx.take(m);
        if self.cx.is_hard(tr) { return crate::paths::cast_whnf(self, x, t, proof) }
        self.cx.push(tr);
        (x, w)
    }

    // Data
    pub fn val(&mut self, e: E) -> A { self.data(e, Want::Val) }
    pub fn has_val(&self, e: E) -> bool { self.l.data.contains_key(&(e, Want::Val, self.l.in_proof)) }
    /// The AnTT type of the elements of t.
    pub fn ty(&mut self, t: E) -> A { self.data(t, Want::Ty) }
    pub fn code(&mut self, t: E) -> A { self.data(t, Want::Code) }
    fn data(&mut self, e: E, want: Want) -> A {
        let key = (e, want, self.l.in_proof);
        if let Some(&(a, t)) = self.l.data.get(&key) { self.cx.push(t); return a }
        deep();
        let (m, _in) = (self.cx.mark(), crate::dec_arith::InData::enter());
        let a = self.data_new(e, want);
        let t = self.cx.take(m);
        self.cx.push(t);
        self.has_own(a, match want { Want::Val => Has::TypeOf(e), Want::Ty => Has::Universe(e), Want::Code => Has::Code(e) }, t);
        self.l.data.insert(key, (a, t));
        a
    }
    fn bundle(&mut self, t: E) -> A {
        let (l, a, c) = (self.alev(t), self.ty(t), self.code(t));
        if !self.cheap() || !self.l.in_proof { return self.base("U-mk", &l, &[a, c]) }
        let o = &mut self.l.o;
        let (ls, u) = ([o.sym("carrier"), o.sym("coded")], o.global("U", &l));
        let (ls, xs) = (o.list(&ls), o.list(&[a, c]));
        let r = o.mk(AN::Record(ls, xs));
        o.optional(u, r)
    }
    /// From a term of U.
    pub fn unbundle(&mut self, a: A, want: Want) -> A {
        match want { Want::Val => a, Want::Ty => self.l.o.proj(a, "carrier"), Want::Code => self.l.o.proj(a, "coded") }
    }
    fn data_new(&mut self, e: E, want: Want) -> A {
        if want != Want::Val {
            let s = self.cx.infer(e);
            let l = self.cx.ensure_sort(s);
            if self.cx.is_zero(l) {
                let c = self.val(e);
                return self.base(if want == Want::Ty { "El" } else { "El-coded'" }, "", &[c]);
            }
        }
        match self.cx.n(e) {
            Sort(l) => {
                if want == Want::Val { return self.bundle(e) }
                let ty = want == Want::Ty;
                if self.cx.is_zero(l) { self.base(if ty { "Ω" } else { "Ω-coded" }, "", &[]) }
                else { let l = level::alevel(&mut self.cx, l); self.base(if ty { "U" } else { "U-coded" }, &l, &[]) }
            }
            Pi(a, b) => {
                let prop = self.cx.is_prop(e);
                if want == Want::Val && !prop { return self.bundle(e) }
                let tag = self.first_tag(a);
                let x = self.fresh(e, a, tag, &[e]);
                let b = self.cx.inst(b, &[x]);
                let (v, ta) = (self.v(x, false), self.ty(a));
                if prop {
                    let m = self.cx.infer(b);
                    self.cx.ensure_sort(m);
                    let (l, c) = (self.alev(a), self.val(b));
                    let c = self.lam(v, c);
                    return self.base("Allᵖ", &l, &[ta, c]);
                }
                let tb = self.ty(b);
                if want == Want::Ty { return self.l.o.mk(AN::Pi(Mode::Explicit, v, ta, tb)) }
                let (l, ca, cb) = (format!("{}, {}", self.alev(a), self.alev(b)), self.code(a), self.code(b));
                let (tb, cb) = (self.l.o.lam(v, tb), self.l.o.lam(v, cb));
                self.base("Π_coded'", &l, &[ta, tb, ca, cb])
            }
            Lam(a, b) => {
                let tag = self.first_tag(a);
                let x = self.fresh(e, a, tag, &[e]);
                let b = self.cx.inst(b, &[x]);
                let (v, b) = (self.v(x, false), self.val(b));
                self.lam(v, b)
            }
            Let(_, v, b) => { if let Some(r) = crate::rec::binding(self, e, want) { return r } let b = self.cx.inst(b, &[v]); self.data(b, want) }
            Nat(n) => { let n = self.cx.nats[n as usize].clone(); self.l.o.nat(n) }
            Str(s) => { let s = self.cx.strs[s as usize].clone(); let e = self.spell(&s); self.val(e) }
            Var(_) => unreachable!(),
            _ => self.apply(e, want),
        }
    }
    fn spell(&mut self, s: &str) -> E {
        let (ch, z) = (self.cx.call("Char", &[], &[]), self.cx.lzero());
        let mut l = self.cx.call("List.nil", &[z], &[ch]);
        for c in s.chars().rev() {
            let n = self.cx.nat(crate::big::Big::of(c as u32));
            let c = self.cx.call("Char.ofNat", &[], &[n]);
            l = self.cx.call("List.cons", &[z], &[ch, c, l])
        }
        self.cx.call("String.ofList", &[], &[l])
    }
    /// e, η-expanded until its head has k more arguments.
    pub fn eta(&mut self, e: E, k: usize) -> E {
        let t = self.cx.infer(e);
        let l = self.cx.above(&[e, t]);
        let (mut xs, mut t, mut names) = (vec![], t, vec![]);
        for i in 0..k {
            let w = if let Pi(..) = self.cx.n(t) { t } else { let (a, b) = self.cx.ensure_pi(t); self.cx.mk(Pi(a, b)) };
            let Pi(a, b) = self.cx.n(w) else { unreachable!() };
            names.push(self.cx.binder.get(&w).copied());
            let x = self.cx.local(l + i as u32, a, 0);
            xs.push(x);
            t = self.cx.inst(b, &[x]);
        }
        let b = self.cx.beta(e, &xs);
        let r = self.cx.bind(Lam, &xs, b);
        let mut y = r;
        for n in names { if let Some(n) = n { self.cx.binder.entry(y).or_insert(n); } let Lam(_, b) = self.cx.n(y) else { break }; y = b }
        r
    }
    /// A datum as an argument.
    pub fn data_arg(&mut self, a: E, dom: E) -> A {
        let t = self.cx.infer(a);
        let (m, v) = (self.cx.mark(), self.val(a));
        let r = self.conv(v, t, dom, false);
        let t = self.cx.squash(m);
        self.has(r, Has::Type(dom), t, 1);
        r
    }
    /// An argument of a first-class function.
    pub fn first_arg(&mut self, a: E, dom: E) -> A { if self.cx.is_prop(dom) { self.proof_arg(a, dom, EL) } else { self.data_arg(a, dom) } }
    /// A proof as an argument, in data or in a proof.
    pub fn proof_arg(&mut self, a: E, p: E, s: Sh) -> A {
        if self.l.in_proof { return self.check(a, p, s) }
        if let Some(b) = crate::rec::found_again(self, a) {
            let (m, mode) = (self.cx.mark(), self.cx.k.mode);
            let frozen = std::mem::replace(&mut self.l.sites.frozen, true);
            let r = attempt(|| self.proof_arg(b, p, s));
            self.l.sites.frozen = frozen;
            match r { Ok(r) => return r, Err(_) => { self.cx.drop_to(m); (self.l.in_proof, self.cx.k.mode) = (false, mode) } }
        }
        let b = crate::rec::contract(&mut self.cx, a); if b != a { if let Some(l) = self.l.rec.label.get(&a).cloned() { self.l.rec.label.insert(b, l); } if self.l.rec.laws.contains(&a) { self.l.rec.laws.insert(b); } return self.proof_arg(b, p, s) }
        let a = if crate::kernel::boxes() { crate::seal::inside(&mut self.cx, u32::MAX, a, p) } else { a };
        let m = self.cx.mark();
        self.l.in_proof = true;
        let r = { let _d = crate::cases::Dearly::of(self.l.item); self.check(a, p, s) };
        self.l.in_proof = false;
        let t = self.cx.take(m);
        if t != 0 && !self.l.hoisted.contains_key(&(r, p)) && self.cx.head_const(a).is_some_and(is_aux_proof) && self.is_hoisted(t) {
            // the lemma that is made here takes in the one that Lean made
            let b = crate::rec::whole(self, a, 20_000);
            if b != a {
                if let Some(l) = self.l.rec.label.get(&a).cloned() { self.l.rec.label.insert(b, l); } if self.l.rec.laws.contains(&a) { self.l.rec.laws.insert(b); }
                let (m, mode) = (self.cx.mark(), self.cx.k.mode);
                match attempt(|| self.proof_arg(b, p, s)) { Ok(h) => return h, Err(_) => { self.cx.drop_to(m); (self.l.in_proof, self.cx.k.mode) = (false, mode) } }
            }
        }
        if t != 0 && self.is_hoisted(t) { if let Some(h) = crate::clauses::over_calls(self, a, p, s) { return h } }
        let h = if t == 0 { r } else { self.hoist(r, a, p, s, t) };
        if !matches!(self.l.o.n(h), AN::Var(_)) { self.l.rec.proofs.insert(h, (a, p, s)); if h != r { self.l.rec.hoists.insert(h); } }
        h
    }
    /// The carrier or the code of a family, as a function of its arguments.
    pub fn family_arg(&mut self, a: E, dom: E, arity: u32, want: Want) -> A {
        if arity == 0 { return self.data(a, want) }
        if matches!(self.cx.n(a), Local(_, t, UNBUNDLED) if self.family(t).is_some_and(|f| f.0 == arity)) && !self.is_plain(a) { return self.var(a, want == Want::Code) }
        let (mut t, mut xs, mut b) = (dom, vec![], a);
        for _ in 0..arity {
            let Pi(d, r) = self.cx.n(t) else { unreachable!() };
            // the binder's own type, where there is one, spares comparisons
            let (named, d) = if let Lam(d2, _) = self.cx.n(b) { (b, d2) } else { (t, d) };
            let tag = self.first_tag(d);
            let x = self.fresh(named, d, tag, &[a, dom, *xs.last().unwrap_or(&a)]);
            xs.push(x);
            t = self.cx.inst(r, &[x]);
            b = self.cx.beta(b, &[x]);
        }
        let r = self.data(b, want);
        let vs: Vec<V> = xs.iter().map(|&x| self.v(x, false)).collect();
        vs.iter().rev().fold(r, |r, &v| self.lam(v, r))
    }
    /// The family of the forms of the predicate a in the shape s, or that they are propositions.
    fn form_arg(&mut self, a: E, dom: E, arity: u32, s: Sh, mere: bool) -> A {
        let (xs, b) = crate::dec_elim::open_family(self, a, dom, arity as usize, &[dom]);
        let r = if mere { let (h, l) = (self.is_prop_form(s, b), self.l.o.sym("prop")); let (l, h) = (self.l.o.list(&[l]), self.l.o.list(&[h])); self.l.o.mk(AN::Record(l, h)) } else { self.form_ty(s, b) };
        let vs: Vec<V> = xs.iter().map(|&x| self.v(x, false)).collect();
        self.l.o.lams(&vs, r)
    }
    /// That El of the predicate a is a family of propositions.
    pub fn mere_arg(&mut self, a: E, dom: E, arity: u32) -> A {
        let (xs, b) = crate::dec_elim::open_family(self, a, dom, arity as usize, &[dom]);
        let (c, vs) = (self.val(b), xs.iter().map(|&x| self.v(x, false)).collect::<Vec<_>>());
        let r = self.at("El-mere", "", &[("{p", c)]);
        self.l.o.lams(&vs, r)
    }
    /// A parameter that is a type (or its Mere) at its arguments.
    pub fn plain_at(&mut self, p: E, code: bool) -> A { let (h, xs) = self.cx.spine(p); let (f, t) = (self.var(h, code), self.cx.local_type(h)); self.first_apply(f, t, &xs) }
    /// The head at the arguments of its telescope, and the type of what is left. coded: explicit parameters become implicit (a code instance).
    pub fn telescope(&mut self, mut f: A, mut t: E, sig: &Sig, takes: &[bool], args: &[E], coded: bool) -> (A, E) {
        let n = args.len().min(sig.params.len());
        let named = (0..n).rposition(|i| coded || sig.params[i].mode != Mode::Explicit || takes[i]).map_or(NONE as usize, |i| i + 1);
        for (i, p) in sig.params[..n].iter().enumerate() {
            if i == named { self.has(f, Has::Rest(t), 0, 0) }
            let Pi(d, b) = self.cx.n(t) else { unreachable!() };
            let (dom, a) = (self.cx.inst(d, &args[..i]), args[i]);
            t = b;
            let (mut mode, mut name, mut code) = (sig.mode(p, coded), &p.name, (p.code_mode, &p.code));
            if let (true, Some(c)) = (coded, &p.coded) { (mode, name) = (c.0, &c.1); if let Some(k) = &c.2 { code = (k.0, &k.1) } }
            let x = match p.kind {
                PK::Data => self.data_arg(a, dom),
                PK::Proof(s) => { if !self.l.in_proof && p.name.chars().count() > 2 { self.l.rec.label.entry(a).or_insert_with(|| p.name.clone()); } self.proof_arg(a, dom, s) }
                PK::Type { arity, .. } => {
                    let form = sig.forms.iter().find(|f| f.0 == i).map(|f| f.1);
                    let (u, x) = (self.cx.infer(a), match form { Some(s) => self.form_arg(a, dom, arity, s, false), None => self.family_arg(a, dom, arity, Want::Ty) });
                    self.conv(x, u, dom, false)
                }
            };
            if mode == Mode::Inst { self.l.sites.args.entry(x).or_insert((a, dom, p.kind, self.l.in_proof)); }
            f = self.l.o.named(f, mode, name, x);
            if let (PK::Type { arity, .. }, true) = (p.kind, takes[i]) {
                let c = if let Some(f) = sig.forms.iter().find(|f| f.0 == i) { self.form_arg(a, dom, arity, f.1, true) } else if p.plain { self.mere_arg(a, dom, arity) } else { self.family_arg(a, dom, arity, Want::Code) };
                f = self.l.o.named(f, code.0, code.1, c);
            }
        }
        (f, self.cx.inst(t, &args[..n]))
    }
    pub fn first_apply(&mut self, mut f: A, mut t: E, args: &[E]) -> A {
        for &a in args {
            let (g, d, b) = self.as_pi(f, t, false);
            let x = self.first_arg(a, d);
            f = self.l.o.app(g, x);
            t = self.cx.inst(b, &[a]);
        }
        f
    }
    /// A projection function at its structure, as a projection.
    /// The structure stands at the parameters that are written.
    pub fn as_proj(&mut self, c: Name, ls: Ls, xs: &[E]) -> (A, E, Option<Sh>) {
        let p = decl(c).proj.unwrap();
        let mut t = self.cx.const_type(c, ls);
        for _ in 0..p.params { let Pi(_, b) = self.cx.n(t) else { unreachable!() }; t = b }
        let Pi(d, _) = self.cx.n(t) else { unreachable!() };
        let d = self.cx.inst(d, &xs[..p.params]);
        let key = (xs[p.params], d, p.index as u32, self.l.in_proof);
        if let Some(&(r, t)) = self.l.projected.get(&key) { self.cx.push(t); return r }
        let m = self.cx.mark();
        let r = self.project(p.index as u32, xs[p.params], Some(d));
        let t = self.cx.take(m);
        self.cx.push(t);
        self.has_own(r.0, match r.2 { Some(s) => Has::Form(s, r.1), None => Has::Type(r.1) }, t);
        self.l.projected.insert(key, (r, t));
        r
    }
    /// Field i of x: the term, its Lean type, and its shape if it is a proof.
    pub fn project(&mut self, i: u32, x: E, at: Option<E>) -> (A, E, Option<Sh>) {
        let mut t = self.cx.infer(x);
        if self.cx.is_prop(t) { return self.project_proof(i, x, at) }
        let mut v = self.val(x);
        if let Some(d) = at { v = self.conv(v, t, d, false); t = d }
        if matches!(self.cx.n(x), Nat(_)) { let u = self.ty(t); v = self.l.o.mk(AN::Ann(u, v)) }
        let (v, w) = self.as_whnf(v, t, false);
        self.field(v, w, i, x)
    }
    fn field(&mut self, v: A, w: E, i: u32, x: E) -> (A, E, Option<Sh>) {
        let Const(s, ls) = self.cx.n(self.cx.head(w)) else { fail!("proj", "{}", self.cx.show(w, 3)) };
        let Kind::Ind(ind) = &decl(s).kind else { fail!("proj", "{}", self.cx.show(w, 3)) };
        let (made, sig) = self.use_sig(ind.ctors[0], ls);
        let kind = sig.params[ind.params + i as usize].kind;
        let turned = made.uniform && self.sig(made.item).params[ind.params + i as usize].kind == PK::Data;
        let (u, _) = self.use_sig(s, ls);
        let label = field_label(u.item, i as usize);
        let own = label == "0" || i == 0 && crate::base::view(u.item);
        if let (true, PK::Data, Some(p)) = (!own && crate::base::made(u.item).is_some(), kind, crate::inst::projection(s, i).filter(|&p| p != self.l.item)) {
            let ((u, sig), t, ps) = (self.use_sig(p, ls), self.cx.const_type(p, ls), self.cx.spine(w).1);
            let g = self.global(&u, "main");
            let g = self.telescope(g, t, &sig, &sig.takes, &ps, false).0;
            let q = &sig.params[ps.len()];
            return (self.l.o.named(g, q.mode, &q.name, v), self.cx.field_type(w, i, x), None);
        }
        if !own { if let Some(f) = crate::ind::made(self, w, &label, false, "") { return (self.l.o.app(f, v), self.cx.field_type(w, i, x), if let PK::Proof(h) = kind { Some(if turned { h } else { EL }) } else { None }) } }
        (crate::ind::project(self, v, w, i as usize).unwrap_or_else(|| self.l.o.proj(v, &label)), self.cx.field_type(w, i, x), if let PK::Proof(h) = kind { Some(h) } else { None })
    }
    fn project_proof(&mut self, i: u32, x: E, at: Option<E>) -> (A, E, Option<Sh>) {
        let was = std::mem::replace(&mut self.l.in_proof, true);
        let (v, s, p) = self.infer(x);
        let (v, s, p) = if self.l.dec.on && matches!(self.shape(s), Shape::El | Shape::Rec) { crate::dec_elim::unfold_at(self, v, s, p, |s| matches!(s, Shape::And(..) | Shape::Iff(..))).unwrap_or((v, s, p)) } else { (v, s, p) };
        let r = if let (Shape::And(a, b), true) = (self.shape(s), true) {
            let xs = self.cx.spine(p).1;
            (self.l.o.proj(v, if i == 0 { "0" } else { "1" }), xs[i as usize], Some(if i == 0 { a } else { b }))
        } else if let Shape::Iff(a, b) = self.shape(s) {
            let (a, b) = if i == 0 { (a, b) } else { (b, a) };
            let t = self.cx.field_type(p, i, x);
            (self.l.o.proj(v, if i == 0 { "0" } else { "1" }), t, Some(self.sh(Shape::Pi(Some(a), b))))
        } else {
            let w = self.cx.quiet(|c| c.whnf(at.unwrap_or(p)));
            let (f, xs) = self.cx.spine(w);
            let c = self.cx.head_const(f).unwrap();
            if c == self.known.and || c == self.known.iff {
                let h = self.coerce(v, s, p, EL, w);
                let (a, b) = (self.val(xs[0]), self.val(xs[1]));
                let and = c == self.known.and;
                let r = self.base(match (and, i) { (true, 0) => "∧ᵖ_left", (true, _) => "∧ᵖ_right", (false, 0) => "↔ᵖ_mp", _ => "↔ᵖ_mpr" }, "", &[a, b, h]);
                (r, self.cx.field_type(w, i, x), Some(if and { EL } else { self.sh(Shape::Pi(Some(EL), EL)) }))
            } else if c == self.known.exists {
                let (t, l) = (self.cx.field_type(w, i, x), self.cx.above(&[w, x]));
                let (h, a) = (self.cx.local(l, w, 0), self.cx.local(l, xs[0], 0));
                let q = self.cx.beta(xs[1], &[a]);
                let b = self.cx.local(l + 1, q, 0);
                let (motive, minor) = (self.cx.bind(Lam, &[h], t), self.cx.bind(Lam, &[a, b], if i == 0 { a } else { b }));
                let Const(_, ls) = self.cx.n(f) else { unreachable!() };
                let ls = self.cx.ls(ls);
                let e = self.cx.call("Exists.rec", &ls, &[xs[0], xs[1], motive, minor, x]);
                (self.check(e, t, EL), t, Some(EL))
            } else {
                let rec = self.sh(Shape::Rec);
                let h = self.coerce(v, s, p, rec, w);
                let h = self.named_term(h, rec, w, |_, h| h);
                self.field(h, w, i, x)
            }
        };
        self.l.in_proof = was;
        r
    }
    pub fn apply(&mut self, e: E, want: Want) -> A {
        if let Some(r) = crate::clauses::fold(self, e) { return self.data(r, want) }
        let (h, xs) = self.cx.spine(e);
        match self.cx.n(h) {
            Lam(..) => { let r = self.cx.beta(h, &xs); self.data(r, want) }
            Let(_, v, b) => { let b = self.cx.inst(b, &[v]); let r = self.cx.beta(b, &xs); self.data(r, want) }
            Local(_, t, UNBUNDLED) => {
                let n = self.family(t).unwrap().0 as usize;
                if xs.len() < n { let r = self.eta(e, n - xs.len()); return self.val(r) }
                if self.is_plain(h) { let (l, a) = (self.plain_sort(h), self.plain_at(e, false)); let l = level::alevel(&self.cx, l); return self.base("⟪◌⟫", &l, &[a]) }
                if want == Want::Val { return self.bundle(e) }
                let f = self.var(h, want == Want::Code);
                self.first_apply(f, t, &xs)
            }
            Local(..) if self.l.rec.me.as_ref().is_some_and(|m| m.x == h) => crate::clauses::call(self, &xs, want),
            LetLocal(..) if self.cx.tag(h) == crate::rec::ALT => crate::rec::alternative(self, h, &xs, want),
            Local(_, t, _) | LetLocal(_, t, _) => { let f = self.var(h, false); let r = self.first_apply(f, t, &xs); self.unbundle(r, want) }
            Proj(_, i, x) => { let (f, t, _) = self.project(i, x, None); let r = self.first_apply(f, t, &xs); let r = self.unbundle(r, want); self.made_of(r, Site::Data(e, want, self.l.in_proof), false); r }
            Const(c, ls) => {
                if let Some(p) = decl(c).proj.filter(|_| self.l.sites.call != Some(e)) {
                    if xs.len() <= p.params { let r = self.eta(e, p.params + 1 - xs.len()); return self.val(r) }
                    let (f, t, _) = self.as_proj(c, ls, &xs);
                    let r = self.first_apply(f, t, &xs[p.params + 1..]);
                    let r = self.unbundle(r, want);
                    self.made_of(r, Site::Data(e, want, self.l.in_proof), true);
                    return r;
                }
                if let Some(r) = self.connective(c, e, &xs) { return r }
                if let Some(x) = self.whole_again(c, e, &xs) { return self.data(x, want) }
                if let Some(r) = crate::rec::inline(self, c, ls, &xs, want) { return r }
                let (u, sig) = self.use_sig(c, ls);
                let least = sig.least();
                if xs.len() < least { let r = self.eta(e, least - xs.len()); return self.val(r) }
                if let Kind::Def(v, _) = &decl(c).kind {
                    if (show(c).rsplit('.').next().unwrap().starts_with("_aux_") || crate::derive::element(c)) && env().size(*v) < 400 { let v = self.cx.const_value(c, ls).unwrap(); let r = self.cx.beta(v, &xs); return self.data(r, want) }
                }
                let t = self.cx.const_type(c, ls);
                match sig.res {
                    Res::Former => {
                        if want == Want::Val { return self.bundle(e) }
                        let coded = want == Want::Code;
                        let f = self.global(&u, if coded { "coded" } else { "main" });
                        let r = self.telescope(f, t, &sig, if coded { &sig.coded_takes } else { &sig.takes }, &xs, coded).0;
                        if coded { self.l.sites.codes.entry(r).or_insert((e, self.l.in_proof)); }
                        r
                    }
                    Res::Proof(_) => fail!("internal", "a proof as data: {}", self.cx.show(e, 2)),
                    _ => {
                        let f = self.global(&u, if sig.res == Res::Pred { "code" } else { "main" });
                        let whole = t;
                        let (f, t) = self.telescope(f, t, &sig, &sig.takes, &xs, false);
                        self.has_rest(f, whole, &sig, &xs);
                        let r = self.first_apply(f, t, &xs[xs.len().min(sig.params.len())..]);
                        crate::rec::made(self, c, &xs, r);
                        self.unbundle(r, want)
                    }
                }
            }
            _ => fail!("internal", "head {}", self.cx.show(e, 2)),
        }
    }
    fn connective(&mut self, c: Name, e: E, xs: &[E]) -> Option<A> {
        let k = &self.known;
        let (name, n) = if c == k.eq { ("Eqᵖ", 3) } else if c == k.and { ("Andᵖ", 2) } else if c == k.or { ("Orᵖ", 2) } else if c == k.iff { ("Iffᵖ", 2) }
            else if c == k.not { ("Notᵖ", 1) } else if c == k.exists { ("Existsᵖ", 2) } else if c == k.tru { ("Trueᵖ", 0) } else if c == k.fals { ("Falseᵖ", 0) } else { return None };
        if xs.len() < n { let r = self.eta(e, n - xs.len()); return Some(self.val(r)) }
        Some(if name == "Eqᵖ" {
            let (l, a, x, y) = self.ends(xs);
            self.base(name, &l, &[a, x, y])
        } else if name == "Existsᵖ" {
            let (l, a, p) = self.ex_parts(xs);
            self.base(name, &l, &[a, p])
        } else {
            let z = self.cx.lzero();
            let prop = self.cx.mk(Sort(z));
            let ys: Vec<A> = xs.iter().map(|&x| self.data_arg(x, prop)).collect();
            self.base(name, "", &ys)
        })
    }
    pub fn ends(&mut self, xs: &[E]) -> (String, A, A, A) { (self.alev(xs[0]), self.ty(xs[0]), self.first_arg(xs[1], xs[0]), self.first_arg(xs[2], xs[0])) }
    pub fn ex_parts(&mut self, xs: &[E]) -> (String, A, A) {
        let z = self.cx.lzero();
        let prop = self.cx.mk(Sort(z));
        let d = self.cx.mk(Pi(xs[0], prop));
        (self.alev(xs[0]), self.ty(xs[0]), self.data_arg(xs[1], d))
    }

    // Proofs
    /// The AnTT type of the proofs of p in the shape s.
    pub fn form_ty(&mut self, s: Sh, p: E) -> A {
        if s == EL { return self.ty(p) }
        let key = (p, s, self.l.in_proof);
        if let Some(&(a, t)) = self.l.forms.get(&key) { self.cx.push(t); return a }
        let m = self.cx.mark();
        let p = if self.shape(s) == Shape::Rec { p } else { self.view(p) };
        let (f, xs) = self.cx.spine(p);
        let r = match self.shape(s) {
            Shape::El => unreachable!(),
            Shape::Rec => {
                let Const(c, ls) = self.cx.n(f) else { unreachable!() };
                let (u, sig) = self.use_sig(c, ls);
                let (g, t) = (self.global(&u, "form"), self.cx.const_type(c, ls));
                self.telescope(g, t, &sig, &sig.takes, &xs, false).0
            }
            Shape::Pi(d, c) => {
                let Pi(a, b) = self.cx.n(p) else { unreachable!() };
                let x = self.fresh(p, a, d.map_or(DATA, proof_tag), &[p]);
                let b = self.cx.inst(b, &[x]);
                let (ta, tb) = (match d { Some(d) => self.form_ty(d, a), None => self.ty(a) }, self.form_ty(c, b));
                let v = self.v(x, false);
                self.l.o.mk(AN::Pi(Mode::Explicit, v, ta, tb))
            }
            Shape::Path => { let (l, a, x, y) = self.ends(&xs); self.base("Path", &l, &[a, x, y]) }
            Shape::And(a, b) => {
                let (a, b) = (self.form_ty(a, xs[0]), self.form_ty(b, xs[1]));
                let v = self.l.o.blank();
                self.l.o.mk(AN::Sigma(v, a, b))
            }
            Shape::Iff(a, b) | Shape::Or(a, b) => {
                let l = format!("{}, {}", self.form_lev(a, xs[0]), self.form_lev(b, xs[1]));
                let (a, b) = (self.form_ty(a, xs[0]), self.form_ty(b, xs[1]));
                let iff = matches!(self.shape(s), Shape::Iff(..));
                self.base(if iff { "◌↔◌" } else { "◌∨₁◌" }, &l, &[a, b])
            }
            Shape::Not(a) => { let l = self.form_lev(a, xs[0]); let a = self.form_ty(a, xs[0]); self.base("¬◌", &l, &[a]) }
            Shape::Ex(b) => {
                let l = self.form_lev(s, p);
                let (x, q) = self.ex_body(&xs);
                let (a, b, v) = (self.ty(xs[0]), self.form_ty(b, q), self.v(x, false));
                let t = self.l.o.mk(AN::Sigma(v, a, b));
                self.base("∥◌∥₁", &l, &[t])
            }
            Shape::Var => self.plain_at(p, false),
            Shape::True => self.base("Unit", "0", &[]),
            Shape::False => self.base("⊥", "", &[]),
        };
        let t = self.cx.take(m);
        self.cx.push(t);
        self.l.forms.insert(key, (r, t));
        r
    }
    /// A term that can stand at a head and more than once.
    pub fn named_term(&mut self, t: A, s: Sh, p: E, f: impl FnOnce(&mut Tr, A) -> A) -> A {
        if self.l.o.inferable(t) { return f(self, t) }
        let u = self.form_ty(s, p);
        let t = self.l.o.mk(AN::Ann(u, t));
        f(self, t)
    }
    /// Do the types of the shape s at p and at q convert? The trace is pushed if so.
    pub fn same_form(&mut self, s: Sh, p: E, q: E) -> bool {
        if p == q { return true }
        let m = self.cx.mark();
        let r = self.same_form_in(s, p, q);
        if !r { self.cx.k.trail.truncate(m) }
        r
    }
    fn same_form_in(&mut self, s: Sh, p: E, q: E) -> bool {
        if p == q { return true }
        let shape = self.shape(s);
        if matches!(shape, Shape::El | Shape::Var) { return self.soft(p, q) }
        let (p, q) = if shape == Shape::Rec { (self.unalias(p), self.unalias(q)) } else { (self.view(p), self.view(q)) };
        let ((f, xs), (g, ys)) = (self.cx.spine(p), self.cx.spine(q));
        match shape {
            Shape::Rec => {
                let (Const(c, l1), Const(d, l2)) = (self.cx.n(f), self.cx.n(g)) else { unreachable!() };
                c == d && (l1 == l2 || self.cx.ls(l1).iter().zip(self.cx.ls(l2)).all(|(&a, b)| self.cx.level_eq(a, b)))
                    && xs.iter().zip(&ys).all(|(&x, &y)| self.soft(x, y))
            }
            Shape::Pi(d, c) => {
                let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(p), self.cx.n(q)) else { unreachable!() };
                if !match d { Some(d) => self.same_form_in(d, a, a2), None => self.soft(a, a2) } { return false }
                let x = self.fresh(p, a, d.map_or(DATA, proof_tag), &[p, q]);
                let (b, b2) = (self.cx.inst(b, &[x]), self.cx.inst(b2, &[x]));
                self.same_form_in(c, b, b2)
            }
            Shape::Path => self.soft(p, q),
            Shape::And(a, b) | Shape::Iff(a, b) | Shape::Or(a, b) => self.same_form_in(a, xs[0], ys[0]) && self.same_form_in(b, xs[1], ys[1]),
            Shape::Not(a) => self.same_form_in(a, xs[0], ys[0]),
            Shape::Ex(b) => {
                if !self.soft(xs[0], ys[0]) { return false }
                let tag = self.first_tag(xs[0]);
                let x = self.fresh(xs[1], xs[0], tag, &[p, q]);
                let (u, v) = (self.cx.beta(xs[1], &[x]), self.cx.beta(ys[1], &[x]));
                self.same_form_in(b, u, v)
            }
            _ => true,
        }
    }
    pub fn not_as_pi(&mut self, s: Sh, p: E) -> (Sh, E) {
        let Shape::Not(a) = self.shape(s) else { return (s, p) };
        let p = self.view(p);
        let (x, f) = (self.cx.spine(p).1[0], self.cx.konst(self.known.fals, &[]));
        let no = self.sh(Shape::False);
        (self.sh(Shape::Pi(Some(a), no)), self.cx.mk(Pi(x, f)))
    }
    pub fn coerce(&mut self, t: A, s: Sh, p: E, s2: Sh, p2: E) -> A {
        self.has_else(t, s, p);
        let m = self.cx.mark();
        if s == s2 && s != EL && self.same_form(s, p, p2) {
            let k = self.cx.take(m);
            if !self.counts(k, p, p2) { return self.opened(t, k).unwrap_or_else(|| { self.cx.push(k); t }) }
            self.cx.drop_to(m)
        }
        if s == EL && s2 == EL { return self.conv(t, p, p2, true) }
        if let Some(r) = self.dec_coerce(t, s, p, s2, p2) { return r }
        let ((u, q), (u2, q2)) = (self.not_as_pi(s, p), self.not_as_pi(s2, p2));
        match (self.shape(u), self.shape(u2)) {
            (Shape::Pi(d, c), Shape::Pi(d2, c2)) if d.is_some() == d2.is_some() => {
                let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(q), self.cx.n(q2)) else { unreachable!() };
                let x = self.fresh_over(q2, a2, d2.map_or(DATA, proof_tag), &[q, q2], t);
                let xv = self.var(x, false);
                let arg = match (d, d2) { (Some(d), Some(d2)) => Some(self.coerce(xv, d2, a2, d, a)), _ => self.soft(a2, a).then_some(xv) };
                if let Some(arg) = arg {
                    let (b, b2) = (self.cx.inst(b, &[x]), self.cx.inst(b2, &[x]));
                    let v = self.v(x, false);
                    return self.named_term(t, s, p, |tr, t| { let r = tr.l.o.app(t, arg); let r = tr.coerce(r, c, b, c2, b2); tr.lam(v, r) });
                }
            }
            (Shape::And(a, b), Shape::And(a2, b2)) => {
                let (xs, ys) = (self.cx.spine(q).1, self.cx.spine(q2).1);
                return self.named_term(t, s, p, |tr, t| {
                    let (x, y) = (tr.l.o.proj(t, "0"), tr.l.o.proj(t, "1"));
                    let r = [tr.coerce(x, a, xs[0], a2, ys[0]), tr.coerce(y, b, xs[1], b2, ys[1])];
                    tr.l.o.tuple(&r)
                });
            }
            (Shape::Iff(a, b), Shape::Iff(a2, b2)) => {
                let (xs, ys) = (self.cx.spine(q).1, self.cx.spine(q2).1);
                return self.named_term(t, s, p, |tr, t| {
                    let r = [(0, a, b, a2, b2), (1, b, a, b2, a2)].map(|(k, a, b, a2, b2)| {
                        let f = tr.l.o.proj(t, ["0", "1"][k]);
                        let (s1, s2) = (tr.sh(Shape::Pi(Some(a), b)), tr.sh(Shape::Pi(Some(a2), b2)));
                        let (p1, p2) = (tr.cx.mk(Pi(xs[k], xs[1 - k])), tr.cx.mk(Pi(ys[k], ys[1 - k])));
                        tr.coerce(f, s1, p1, s2, p2)
                    });
                    tr.l.o.tuple(&r)
                });
            }
            _ => {}
        }
        let h = self.to_el(t, s, p);
        let h = self.conv(h, p, p2, true);
        self.from_el(h, s2, p2)
    }
    /// λ h. f h, for a new variable h that proves p in the shape s.
    pub fn over(&mut self, s: Sh, p: E, es: &[E], t: Option<A>, f: impl FnOnce(&mut Tr, A) -> A) -> A {
        let h = if let Some(t) = t { self.fresh_over(u32::MAX, p, proof_tag(s), es, t) } else { self.fresh(u32::MAX, p, proof_tag(s), es) };
        let (v, x) = (self.v(h, false), self.var(h, false));
        let r = f(self, x);
        self.lam(v, r)
    }
    pub fn to_el(&mut self, t: A, s: Sh, p: E) -> A { self.across(t, s, p, true) }
    pub fn from_el(&mut self, t: A, s: Sh, p: E) -> A { self.across(t, s, p, false) }
    /// enc: from the shape s to El, else back.
    pub fn across(&mut self, t: A, s: Sh, p0: E, enc: bool) -> A {
        self.has_else(t, if enc { s } else { EL }, p0);
        let shape = self.shape(s);
        if shape == Shape::El { return t }
        if self.l.dec.on { if let Some(r) = crate::dec_elim::across(self, t, s, p0, enc) { return r } }
        if let Some(r) = self.long_step(t, s, p0, enc) { return r }
        let p = if shape == Shape::Rec { self.unalias(p0) } else { self.view(p0) };
        if p != p0 { let ok = self.soft(p0, p); assert!(ok) }
        let (f, xs) = self.cx.spine(p);
        match shape {
            Shape::El => unreachable!(),
            Shape::Rec => {
                let Const(c, ls) = self.cx.n(f) else { unreachable!() };
                if !matches!(&decl(c).kind, Kind::Ind(i) if i.structure_like()) {
                    if enc { return self.named_term(t, s, p, |tr, t| tr.l.o.proj(t, "out")) }
                    let (l, x) = (self.l.o.sym("out"), self.l.o.list(&[t]));
                    let l = self.l.o.list(&[l]);
                    let (r, u) = (self.l.o.mk(AN::Record(l, x)), self.form_ty(s, p));
                    return if self.small(&[]) { self.l.o.optional(u, r) } else { self.l.o.mk(AN::Ann(u, r)) };
                }
                let (u, sig) = self.use_sig(c, ls);
                let (g, ty) = (self.global(&u, if enc { "enc" } else { "dec" }), self.cx.const_type(c, ls));
                let g = self.telescope(g, ty, &sig, &sig.takes, &xs, false).0;
                self.l.o.app(g, t)
            }
            Shape::Pi(d, c) => {
                let Pi(a, b) = self.cx.n(p) else { unreachable!() };
                let tag = self.first_tag(a);
                let x = self.fresh(p, a, tag, &[p]);
                let bx = self.cx.inst(b, &[x]);
                let (l, ta, vb, v) = (self.alev(a), self.ty(a), self.val(bx), self.v(x, false));
                let vb = self.lam(v, vb);
                if enc {
                    let f = if d.unwrap_or(EL) == EL && c == EL { t } else {
                        let x = self.fresh_over(p, a, tag, &[p], t);
                        let (bx, v, xv) = (self.cx.inst(b, &[x]), self.v(x, false), self.var(x, false));
                        let arg = match d { Some(d) => self.from_el(xv, d, a), None => xv };
                        self.named_term(t, s, p, |tr, t| { let r = tr.l.o.app(t, arg); let r = tr.to_el(r, c, bx); tr.lam(v, r) })
                    };
                    self.base("∀ᵖ_intro", &l, &[ta, vb, f])
                } else {
                    let y = self.fresh_over(p, a, d.map_or(DATA, proof_tag), &[p], t);
                    let (by, yv, w) = (self.cx.inst(b, &[y]), self.var(y, false), self.v(y, false));
                    let arg = match d { Some(d) => self.to_el(yv, d, a), None => yv };
                    let r = self.base("∀ᵖ_elim", &l, &[ta, vb, t, arg]);
                    let r = self.from_el(r, c, by);
                    self.lam(w, r)
                }
            }
            Shape::Path => {
                let (l, a, x, y) = self.ends(&xs);
                if enc { self.base("≡ᵖ_intro", &l, &[a, x, y, t]) } else { let c = self.code(xs[0]); self.base("≡ᵖ_elim", &l, &[a, c, x, y, t]) }
            }
            Shape::And(a, b) => {
                let (u, v) = (self.val(xs[0]), self.val(xs[1]));
                if enc {
                    self.named_term(t, s, p, |tr, t| {
                        let (x, y) = (tr.l.o.proj(t, "0"), tr.l.o.proj(t, "1"));
                        let (x, y) = (tr.to_el(x, a, xs[0]), tr.to_el(y, b, xs[1]));
                        tr.base("∧ᵖ_intro", "", &[u, v, x, y])
                    })
                } else {
                    let (x, y) = (self.base("∧ᵖ_left", "", &[u, v, t]), self.base("∧ᵖ_right", "", &[u, v, t]));
                    let r = [self.from_el(x, a, xs[0]), self.from_el(y, b, xs[1])];
                    self.l.o.tuple(&r)
                }
            }
            Shape::Iff(a, b) => {
                let (u, v, e) = (self.val(xs[0]), self.val(xs[1]), self.sh(Shape::Pi(Some(EL), EL)));
                self.named_term(t, if enc { s } else { EL }, p, |tr, t| {
                    let r = [(0, a, b), (1, b, a)].map(|(k, a, b)| {
                        let (s1, q) = (tr.sh(Shape::Pi(Some(a), b)), tr.cx.mk(Pi(xs[k], xs[1 - k])));
                        if enc { let f = tr.l.o.proj(t, ["0", "1"][k]); tr.coerce(f, s1, q, e, q) }
                        else { let f = tr.base(["↔ᵖ_mp", "↔ᵖ_mpr"][k], "", &[u, v, t]); tr.coerce(f, e, q, s1, q) }
                    });
                    if enc { tr.base("↔ᵖ_intro", "", &[u, v, r[0], r[1]]) } else { tr.l.o.tuple(&r) }
                })
            }
            Shape::Or(a, b) => {
                let l = format!("{}, {}", self.form_lev(a, xs[0]), self.form_lev(b, xs[1]));
                let (u, v, x, y) = (self.val(xs[0]), self.val(xs[1]), self.form_ty(a, xs[0]), self.form_ty(b, xs[1]));
                let [f, g] = [(a, xs[0]), (b, xs[1])].map(|(a, q)| self.over(if enc { a } else { EL }, q, &[p], None, |tr, h| tr.across(h, a, q, enc)));
                self.base(if enc { "∨ᵖ_intro" } else { "∨ᵖ_elim" }, &l, &[u, v, x, y, f, g, t])
            }
            Shape::Not(a) => {
                let u = self.val(xs[0]);
                if enc {
                    let f = if a == EL { t } else { self.named_term(t, s, p, |tr, t| tr.over(EL, xs[0], &[p], Some(t), |tr, h| { let h = tr.from_el(h, a, xs[0]); tr.l.o.app(t, h) })) };
                    self.base("¬ᵖ_intro", "", &[u, f])
                } else {
                    let f = self.base("¬ᵖ_elim", "", &[u, t]);
                    if a == EL { f } else { self.over(a, xs[0], &[p], Some(t), |tr, h| { let h = tr.to_el(h, a, xs[0]); tr.l.o.app(f, h) }) }
                }
            }
            Shape::Ex(b) => {
                let (l, a, pr) = self.ex_parts(&xs);
                let (x, q) = self.ex_body(&xs);
                let (l, tq, v) = (format!("{l}, {}", self.form_lev(b, q)), self.form_ty(b, q), self.v(x, false));
                let f = self.over(if enc { b } else { EL }, q, &[p, x], None, |tr, h| tr.across(h, b, q, enc));
                let (tq, f) = (self.l.o.lam(v, tq), self.l.o.lam(v, f));
                if !enc && self.l.o.inferable(t) && self.small(&[a, pr, tq]) { let (u, r) = (self.form_ty(s, p), self.base("ex-out-con", "", &[t, f])); return self.l.o.optional(u, r) }
                self.base(if enc { "∃ᵖ_intro" } else { "∃ᵖ_elim" }, &l, &[a, pr, tq, f, t])
            }
            Shape::Var => {
                let (l, a) = (self.form_lev(s, p), self.form_ty(s, p));
                if enc { self.at("prf", &l, &[("{P", a), ("", t)]) } else { let m = self.plain_at(p, true); self.at("unbox", &l, &[("{P", a), ("⦃m", m), ("", t)]) }
            }
            Shape::True => if enc { self.base("⊤ᵖ_intro", "", &[]) } else { self.base("tt", "0", &[]) },
            Shape::False => self.base(if enc { "⊥ᵖ_intro" } else { "⊥ᵖ_elim" }, "", &[t]),
        }
    }

    /// e proves p in the shape s.
    pub fn check(&mut self, e: E, p: E, s: Sh) -> A {
        if let Some(&(a, t)) = self.l.checked.get(&(e, p, s)) { self.cx.push(t); return a }
        deep();
        let (m, from) = (self.cx.mark(), self.weight());
        let a = if self.l.dec.on { self.in_part(e, p, s) } else { self.check_new(e, p, s) };
        let t = self.cx.take(m);
        let (a, t) = if self.l.dec.on && !self.l.sites.frozen { self.unsealed(a, t) } else { (a, t) };
        let (a, t) = self.opened_whole(a, t);
        let (a, t) = self.split(a, e, p, s, t, from);
        self.cx.push(t);
        self.has(a, Has::Form(s, p), t, 1);
        self.l.checked.insert((e, p, s), (a, t));
        a
    }
    /// A let or a redex at the head: the bound type, value, and the node that names it; or the term with the value put in.
    pub fn binding(&mut self, e: E) -> Option<Result<(E, E, E, E, Vec<E>), E>> {
        let (h, xs) = self.cx.spine(e);
        let (a, v, b, rest, node) = match self.cx.n(h) {
            Lam(a, b) if !xs.is_empty() => (a, xs[0], b, &xs[1..], h),
            Let(a, v, b) => (a, v, b, &xs[..], h),
            Const(c, _) if c == self.known.let_fun && xs.len() >= 4 => { let r = self.cx.apps(xs[3], &[&xs[2..3], &xs[4..]].concat()); return Some(Err(r)) }
            _ => return None,
        };
        if !self.cx.is_prop(a) || matches!(self.cx.n(v), Local(_, t, _) if t == a) {
            let b = self.cx.inst(b, &[v]);
            return Some(Err(self.cx.apps(b, rest)));
        }
        if self.cheap() && self.l.split.whole.is_some() && self.uses(b, 0, &mut Map::default()) < 2 {
            let z = self.cx.lzero();
            let v = self.cx.call("id", &[z], &[a, v]);
            let b = self.cx.inst(b, &[v]);
            return Some(Err(self.cx.apps(b, rest)));
        }
        Some(Ok((a, v, b, node, rest.to_vec())))
    }
    /// How often the variable k stands in e, written out as a tree; 2 for more.
    pub fn uses(&self, e: E, k: u32, seen: &mut Map<(E, u32), u8>) -> u8 {
        if self.cx.loose(e) <= k { return 0 }
        if let Var(j) = self.cx.n(e) { return (j == k) as u8 }
        if let Some(&r) = seen.get(&(e, k)) { return r }
        deep();
        let mut r = 0;
        self.cx.n(e).map(|x, d| { if r < 2 { r += self.uses(x, k + d, seen) } x });
        seen.insert((e, k), r.min(2));
        r.min(2)
    }
    pub fn bound(&mut self, (a, v, b, node, rest): (E, E, E, E, Vec<E>), es: &[E]) -> (E, A, A, E) {
        let s = self.shape_of(a, Style::Native, false);
        let x = self.fresh(node, a, proof_tag(s), es);
        let (ta, tv) = (self.form_ty(s, a), self.check(v, a, s));
        let b = self.cx.inst(b, &[x]);
        (x, ta, tv, self.cx.apps(b, &rest))
    }
    pub fn check_new(&mut self, e: E, p: E, s: Sh) -> A {
        match self.binding(e) {
            Some(Err(r)) => return self.check(r, p, s),
            Some(Ok(b)) => {
                let (x, ta, tv, b) = self.bound(b, &[e, p]);
                let (r, v) = (self.check(b, p, s), self.v(x, false));
                return self.l.o.mk(AN::Let(v, ta, tv, r));
            }
            None => {}
        }
        if let Lam(a, b) = self.cx.n(e) {
            let (u, q) = self.not_as_pi(s, p);
            if let Shape::Pi(d, c) = self.shape(u) {
                let Pi(a2, b2) = self.cx.n(q) else { unreachable!() };
                if d.is_some() || self.soft(a, a2) {
                    let x = self.fresh(e, if d.is_some() { a2 } else { a }, d.map_or(DATA, proof_tag), &[e, q]);
                    let (b, b2) = (self.cx.inst(b, &[x]), self.cx.inst(b2, &[x]));
                    let (r, v) = (self.check(b, b2, c), self.v(x, false));
                    return self.lam(v, r);
                }
            } else {
                if let Some((f, u, w)) = self.step_at(p, "lam") {
                    let r = self.check(e, w, u);
                    let r = self.l.o.app(f, r);
                    return self.coerce(r, EL, p, s, p);
                }
                if let Some((f, q, u, w)) = self.fold_part(p, s, "fold") {
                    let r = self.check(e, w, u);
                    let r = self.l.o.app(f, r);
                    return if crate::dec_elim::coded_fold(self.cx.head_const(q).unwrap()) { self.coerce(r, EL, q, s, p) } else { r };
                }
                let (a2, b2) = self.cx.quiet(|c| c.ensure_pi(p));
                let (w, d) = (self.cx.mk(Pi(a2, b2)), self.cx.is_prop(a2).then_some(EL));
                let u = self.sh(Shape::Pi(d, EL));
                let r = self.check(e, w, u);
                return self.coerce(r, u, w, s, p);
            }
        }
        if let Some(r) = self.shortcut(e, p, s) { return r }
        if let Some(r) = self.line_check(e, p, s) { return r }
        let (t, s1, p1) = self.infer(e);
        let r = self.coerce(t, s1, p1, s, p);
        if match self.cx.n(self.cx.head(e)) { Const(c, _) => decl(c).proj.is_some(), Proj(..) => true, _ => false } { self.made_of(r, Site::Proof(e, p, s), false) }
        r
    }
    /// Introductions against their native forms.
    fn shortcut(&mut self, e: E, p: E, s: Sh) -> Option<A> {
        let c = self.cx.head_const(e)?;
        let shape = self.shape(s);
        let k = &self.known;
        match shape {
            Shape::Path | Shape::El if c == k.refl || c == k.rfl => crate::paths::refl(self, p, s),
            Shape::And(a, b) if c == k.and_intro => {
                let (xs, ys) = (self.cx.spine(e).1, self.cx.spine(p).1);
                if xs.len() != 4 { return None }
                let r = [self.check(xs[2], ys[0], a), self.check(xs[3], ys[1], b)];
                Some(self.l.o.tuple(&r))
            }
            Shape::Iff(a, b) if c == k.iff_intro => {
                let (xs, ys) = (self.cx.spine(e).1, self.cx.spine(p).1);
                if xs.len() != 4 { return None }
                let r = [(0, a, b), (1, b, a)].map(|(i, a, b)| {
                    let (s, q) = (self.sh(Shape::Pi(Some(a), b)), self.cx.mk(Pi(ys[i], ys[1 - i])));
                    self.check(xs[2 + i], q, s)
                });
                Some(self.l.o.tuple(&r))
            }
            _ => None,
        }
    }
    /// The term, its shape and what it proves.
    pub fn infer(&mut self, e: E) -> (A, Sh, E) {
        if let Some(&(a, s, p, t)) = self.l.inferred.get(&e) { self.cx.push(t); return (a, s, p) }
        deep();
        let m = self.cx.mark();
        let (a, s, p) = match self.dec_infer(e) { Some(r) => r, None => self.infer_new(e) };
        let t = self.cx.take(m);
        self.cx.push(t);
        self.has_own(a, Has::Form(s, p), t);
        self.l.inferred.insert(e, (a, s, p, t));
        (a, s, p)
    }
    pub fn stated(&mut self, e: E, p: E) -> (A, Sh, E) {
        let s = self.shape_of(p, Style::Native, false);
        let (u, r) = (self.form_ty(s, p), self.check(e, p, s));
        (self.l.o.mk(AN::Ann(u, r)), s, p)
    }
    /// The conversion is soft and unfolds little. The trace is pushed if so.
    pub fn near(&mut self, a: E, b: E) -> bool {
        if a == b { return true }
        if self.wide(a) || self.wide(b) { return false }
        let m = self.cx.mark();
        if !self.soft(a, b) { return false }
        let t = self.cx.take(m);
        if self.cx.needs(t).unfold.len() > NEAR { return false }
        self.cx.push(t);
        true
    }
    /// e proves p. Its own term, shape and type, if antt infers a type near p.
    fn unstated(&mut self, e: E, p: E) -> Option<(A, Sh, E)> {
        if !self.cheap() || self.l.split.whole.is_none() || matches!(self.cx.n(e), Lam(..)) || self.cx.head_const(e).is_some_and(|c| crate::lines::checked(c)) { return None }
        let q = self.cx.infer(e);
        let m = self.cx.mark();
        if !self.near(q, p) { return None }
        self.cx.drop_to(m);
        let r = self.infer(e);
        self.l.o.inferable(r.0).then_some(r)
    }
    pub fn infer_new(&mut self, e: E) -> (A, Sh, E) {
        match self.binding(e) {
            Some(Err(r)) => return self.infer(r),
            Some(Ok(b)) if self.cheap() && self.l.split.whole.is_some() => {
                let (m, p) = (self.cx.mark(), self.cx.infer(e));
                let (x, ta, tv, b) = self.bound(b, &[e, p]);
                let q = self.cx.infer(b);
                if q == p && !matches!(self.cx.n(b), Lam(..)) {
                    let ((r, s, q), v) = (self.infer(b), self.v(x, false));
                    if self.cx.level(q) < self.cx.level(x) { return (self.l.o.mk(AN::Let(v, ta, tv, r)), s, q) }
                }
                self.cx.drop_to(m);
                return self.stated(e, p)
            }
            Some(Ok(_)) => { let p = self.cx.infer(e); return self.stated(e, p) }
            None => {}
        }
        if let Some(b) = crate::rec::found_again(self, e) { return self.infer(b) }
        if let Some(r) = self.line_infer(e) { return r }
        let (h, xs) = self.cx.spine(e);
        let (t, s, p, from) = match self.cx.n(h) {
            Lam(..) => { let p = self.cx.infer(e); return self.stated(e, p) }
            Local(_, p, tag) if tag & 0xfffff > 1 => (self.var(h, false), (tag & 0xfffff) - 2, p, 0),
            Proj(_, i, x) => { let (t, p, s) = self.project(i, x, None); let Some(s) = s else { fail!("internal", "a field is no proof: {}", self.cx.show(e, 2)) }; (t, s, p, 0) }
            Const(c, ls) => {
                if let Some(pr) = decl(c).proj.filter(|_| self.l.sites.call != Some(e)) {
                    if xs.len() <= pr.params { let r = self.eta(e, pr.params + 1 - xs.len()); return self.infer(r) }
                    let (t, p, s) = self.as_proj(c, ls, &xs);
                    let Some(s) = s else { fail!("internal", "a field is no proof: {}", self.cx.show(e, 2)) };
                    (t, s, p, pr.params + 1)
                } else if c == self.known.id && xs.len() >= 2 && self.cx.is_prop(xs[0]) {
                    let (t, s, p) = self.unstated(xs[1], xs[0]).unwrap_or_else(|| self.stated(xs[1], xs[0]));
                    (t, s, p, 2)
                } else {
                    let (u, sig) = self.use_sig_at(c, ls, &xs);
                    let Res::Proof(mut s) = sig.res else { fail!("internal", "data as a proof: {}", self.cx.show(e, 2)) };
                    if matches!(decl(c).kind, Kind::Ctor { .. }) { crate::rec::inline(self, c, ls, &xs, Want::Val); }
                    let n = sig.params.len();
                    if xs.len() < n {
                        if let Some(k) = sig.params[xs.len()..].iter().rposition(|p| p.mode != Mode::Explicit || matches!(p.kind, PK::Type { .. })) {
                            let r = self.eta(e, k + 1);
                            return self.infer(r);
                        }
                        for q in sig.params[xs.len()..].iter().rev() { s = self.sh(Shape::Pi(if let PK::Proof(d) = q.kind { Some(d) } else { None }, s)) }
                    }
                    let (f, ty) = (self.global(&u, "main"), self.cx.const_type(c, ls));
                    let (f, p) = self.telescope(f, ty, &sig, &sig.takes, &xs, false);
                    self.has_rest(f, ty, &sig, &xs);
                    self.called(f, c, ls, &sig, &xs);
                    (f, s, p, n.min(xs.len()))
                }
            }
            _ => fail!("internal", "proof head {}", self.cx.show(e, 2)),
        };
        self.apply_proof(t, s, p, &xs[from..])
    }
    /// The proof t of p at further arguments.
    pub fn apply_proof(&mut self, mut t: A, mut s: Sh, mut p: E, xs: &[E]) -> (A, Sh, E) {
        for &a in xs {
            if let Some((f, u, w)) = if matches!(self.shape(s), Shape::El | Shape::Rec) { self.step_at(p, "app") } else { None } { let h = self.to_el(t, s, p); (t, s, p) = (self.l.o.app(f, h), u, w) }
            if let Some((f, q, u, w)) = self.fold_part(p, s, "unfold") {
                let h = if crate::dec_elim::coded_fold(self.cx.head_const(q).unwrap()) { self.to_el(t, s, p) } else { t };
                (t, s, p) = (self.l.o.app(f, h), u, w)
            }
            let (u, q) = self.not_as_pi(s, p);
            if let Shape::Pi(d, c) = self.shape(u) {
                let Pi(dom, b) = self.cx.n(q) else { unreachable!() };
                let x = match d { Some(d) => self.check(a, dom, d), None => self.data_arg(a, dom) };
                (t, s, p) = (self.l.o.app(t, x), c, self.cx.inst(b, &[a]));
            } else if let Some(r) = if self.l.dec.on && !matches!(self.cx.n(p), Pi(..)) { crate::dec_elim::unfold_at(self, t, s, p, |s| matches!(s, Shape::Pi(..) | Shape::Not(_))) } else { None } {
                (t, s, p) = self.apply_proof(r.0, r.1, r.2, &[a]);
            } else {
                let h = self.to_el(t, s, p);
                let (h, dom, b) = self.as_pi(h, p, true);
                let w = self.cx.mk(Pi(dom, b));
                let tag = self.first_tag(dom);
                let x = self.fresh(w, dom, tag, &[w]);
                let bx = self.cx.inst(b, &[x]);
                let (l, ta, vb, v) = (self.alev(dom), self.ty(dom), self.val(bx), self.v(x, false));
                let (vb, y) = (self.lam(v, vb), self.first_arg(a, dom));
                (t, s, p) = (self.base("∀ᵖ_elim", &l, &[ta, vb, h, y]), EL, self.cx.inst(b, &[a]));
            }
        }
        (t, s, p)
    }
}
