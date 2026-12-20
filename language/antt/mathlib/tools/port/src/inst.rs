// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Instances in the readable layer: slots and calls of projection functions, and which definitions take the mark.
use crate::base;
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::{LazyLock, RwLock};

/// A proof is taken from the goal under shut names too.
static PROOFS: LazyLock<RwLock<Set<(String, String)>>> = LazyLock::new(Default::default);
pub fn said_proof(name: &str, binder: &str) -> bool { PROOFS.read().unwrap().contains(&(name.into(), binder.into())) }
/// What a node was made of: a projection at its arguments.
#[derive(Clone, Copy)]
pub enum Site { Data(E, Want, bool), Proof(E, E, Sh) }
#[derive(Default)]
pub struct Sites { pub at: Map<A, Site>, /// This term is to be written as a call.
    pub call: Option<E>, /// No slot may be added.
    pub frozen: bool, /// All that may be open counts as open.
    loose: bool, heads: Vec<E>, /// A proof that stands bare is told too.
    proofs: bool, /// A shut name tells nothing.
    strict: bool, busy: Set<A>, /// The body of the slot.
    root: A, done: Map<A, A>, /// Instance arguments: the term, its type, its kind, whether in a proof.
    pub args: Map<A, (E, E, PK, bool)>, /// The codes of named types.
    pub codes: Map<A, (E, bool)>, looks: Map<A, bool>, plain: Map<A, A>, /// Proofs of classes that are lemmas.
    pub named: Map<A, A>, /// Codes that the slot does not take.
    pub missing: Set<V> }

static PROJS: LazyLock<Map<(Name, u32), Name>> = LazyLock::new(|| crate::items::all_constants().into_iter().filter_map(|c| {
    let p = decl(c).proj?;
    let Kind::Ctor { ind, .. } = decl(p.ctor).kind else { return None };
    Some(((ind, p.index as u32), c))
}).collect());
/// The projection function, where it has a slot.
pub fn projection(s: Name, i: u32) -> Option<Name> { PROJS.get(&(s, i)).copied().filter(|&p| has_slot(p)) }
fn structure(c: Name) -> Name { let Kind::Ctor { ind, .. } = decl(decl(c).proj.unwrap().ctor).kind else { unreachable!() }; ind }
/// The projection function has a slot, or the base has its notation.
pub fn callable(c: Name) -> bool { let s = structure(c); base::all(s).is_empty() || decl(s).class }
pub fn has_slot(item: ItemId) -> bool { base::all(structure(level::item_mask(item).0)).is_empty() }

/// INST.tsv of the base.
static LOCAL: std::sync::OnceLock<Set<Name>> = std::sync::OnceLock::new();
/// Lean marks it, or it is the projection to a parent.
pub fn instance(c: Name) -> bool {
    let d = decl(c);
    if d.instance { return true }
    // what Lean's files make a local instance
    if LOCAL.get().is_some_and(|l| l.contains(&c)) { return true }
    if !d.proj.is_some_and(|p| p.class) { return false }
    let Some(parent) = show(c).rsplit('.').next().unwrap().strip_prefix("to") else { return false };
    env().binders(d.ty).len() == d.proj.unwrap().params + 1 && env().constants(d.ty).iter().any(|&k| decl(k).class && show(k).rsplit('.').next() == Some(parent))
}
static VIAS: std::sync::OnceLock<Map<Name, Vec<Name>>> = std::sync::OnceLock::new();
/// Joins the shortcuts of base/inst, by their classes.
pub fn join(env: &mut Env, dir: &str) {
    let Ok(text) = std::fs::read_to_string(format!("{dir}/TrVia.tsv")) else { return };
    // + or no sign: it gets a slot. ~: no slot, its value is written. =: one of Lean's own
    let names: Vec<(&str, char)> = text.lines().chain(["=RingHomSurjective.ids", "=Nat.instNeZeroSucc", "=UnivLE.self"]).map(|n| match n.strip_prefix(['+', '~', '=']) { Some(x) => (x, n.chars().next().unwrap()), None => (n, '+') }).collect();
    env.join_notes(&format!("{dir}/TrVia.dump"), &names.iter().filter(|n| n.1 != '=').map(|n| (n.0, n.1 == '+')).collect::<Vec<_>>());
    let mut m: Map<Name, Vec<Name>> = Map::default();
    for (n, k) in names {
        let Some(d) = env.ids.get(n).and_then(|&c| env.decls[c as usize].as_mut()) else { continue };
        d.instance = k != '~';
        let (c, ty) = (d.name, d.ty);
        if let Some(k) = env.result_head(ty) { m.entry(k).or_default().push(c) }
    }
    let _ = VIAS.set(m);
}
/// NOINST.tsv of the base and the files in TR_NOINST: names (Lean's or AnTT's) that take no mark.
static NOINST: LazyLock<RwLock<Set<String>>> = LazyLock::new(Default::default);
pub fn load(based: &str) {
    let _ = LOCAL.set(std::fs::read_to_string(format!("{based}/INST.tsv")).unwrap_or_default().lines().filter_map(find).collect());
    let more = std::env::var("TR_NOINST").unwrap_or_default();
    for f in [format!("{based}/NOINST.tsv").as_str()].into_iter().chain(more.split(':')) {
        for l in std::fs::read_to_string(f).unwrap_or_default().lines() { if let Some(n) = l.split('\t').next().filter(|n| !n.is_empty()) { NOINST.write().unwrap().insert(n.into()); } }
    }
}

/// Names that antt takes as instances and finds, though unfit doubts it.
static MARK: LazyLock<Set<&str>> = LazyLock::new(|| include_str!("../base/MARK.txt").lines().collect());
pub fn off(n: &str) -> bool { NOINST.read().unwrap().contains(n) }

impl Tr {
    pub fn made_of(&mut self, a: A, s: Site, written: bool) {
        // An operation of a class with plain arguments is known by its head too, for terms that were made from this one.
        if let Site::Data(e, Want::Val, proof) = s {
            let (f, xs) = self.cx.spine(e);
            let (mut h, mut k) = (a, 0);
            while let AN::App(g, _) = self.l.o.n(h) { h = g; k += 1 }
            if let (Const(c, ls), AN::Proj(..), true) = (self.cx.n(f), self.l.o.n(h), k > 0 && self.open.is_some() && !self.l.sites.at.contains_key(&h)) {
                let p = decl(c).proj.unwrap();
                if p.class && xs.len() == p.params + 1 + k && env().binders(decl(c).ty)[p.params + 1..].iter().all(|b| b.1 == Bi::Explicit) && env().former(decl(c).ty).is_none() && attempt(|| self.use_sig(c, ls).1.least()).is_ok_and(|n| n <= p.params + 1) {
                    let e = self.cx.apps(f, &xs[..=p.params]);
                    self.l.sites.at.insert(h, Site::Data(e, Want::Val, proof));
                }
            }
        }
        if written { self.l.sites.at.insert(a, s); } else { self.l.sites.at.entry(a).or_insert(s); }
    }
    /// e as the application of a projection function.
    pub fn as_function(&mut self, e: E) -> Option<(Name, E)> {
        let (h, xs) = self.cx.spine(e);
        match self.cx.n(h) {
            Const(c, _) => Some((c, e)),
            Proj(s, i, x) => {
                let c = *PROJS.get(&(s, i))?;
                let w = self.cx.quiet(|k| { let t = k.infer(x); k.whnf(t) });
                let (f, ps) = self.cx.spine(w);
                let Const(_, ls) = self.cx.n(f) else { return None };
                let f = self.cx.mk(Const(c, ls));
                Some((c, self.cx.apps(f, &[&ps[..], &[x], &xs[..]].concat())))
            }
            _ => None,
        }
    }
    fn site_fn(&mut self, a: A) -> Option<Name> {
        let (Site::Data(e, ..) | Site::Proof(e, ..)) = *self.l.sites.at.get(&a)?;
        match self.cx.n(self.cx.head(e)) { Const(c, _) => Some(c), Proj(s, i, _) => PROJS.get(&(s, i)).copied(), _ => None }
    }
    /// Its head is a class, behind arrows and reducible definitions.
    pub fn is_class(&mut self, mut t: E) -> bool {
        for _ in 0..20 {
            while let Pi(_, b) = self.cx.n(t) { t = b }
            let (f, xs) = self.cx.spine(t);
            let Const(c, ls) = self.cx.n(f) else { return false };
            let d = decl(c);
            if d.class { return true }
            if d.red != Red::Reducible || !matches!(d.kind, Kind::Def(..)) || d.proj.is_some() { return false }
            let Some(v) = self.cx.const_value(c, ls) else { return false };
            t = v;
            for _ in &xs { let Lam(_, b) = self.cx.n(t) else { return false }; t = b }
        }
        false
    }
    /// The class that an abbreviation stands for. Its record is the abbreviation's form.
    pub fn unalias(&mut self, p: E) -> E {
        let (f, xs) = self.cx.spine(p);
        let Const(c, ls) = self.cx.n(f) else { return p };
        let d = decl(c);
        if d.red != Red::Reducible || !matches!(d.kind, Kind::Def(..)) || d.proj.is_some() || !base::all(c).is_empty() || env().binders(d.ty).len() != xs.len() { return p }
        let v = self.cx.const_value(c, ls).unwrap();
        let q = self.cx.beta(v, &xs);
        let q = self.unalias(q);
        if self.cx.head_const(q).is_some_and(|k| decl(k).class) && self.has_form(q) && self.shows_all(c) { q } else { p }
    }
    /// The class behind an abbreviation that has a record of its own.
    pub fn behind(&mut self, p: E) -> Option<E> {
        let (f, xs) = self.cx.spine(p);
        let Const(c, ls) = self.cx.n(f) else { return None };
        let d = decl(c);
        if d.red != Red::Reducible || !matches!(d.kind, Kind::Def(..)) || d.proj.is_some() || !base::all(c).is_empty() || env().binders(d.ty).len() != xs.len() || self.unalias(p) != p { return None }
        let v = self.cx.const_value(c, ls).unwrap();
        let q = self.cx.beta(v, &xs);
        (self.is_class(q) && self.has_form(q)).then_some(q)
    }
    /// The instance from that class.
    pub fn bridge(&mut self, item: ItemId, p: E, xs: &[E], binders: &[Binder]) -> Option<Slot> {
        let q = self.behind(p)?;
        let rec = self.sh(Shape::Rec);
        let h = self.cx.local(xs.len() as u32 + 1, q, proof_tag(rec));
        let (var, x, ty, result) = (self.v(h, false), self.var(h, false), self.form_ty(rec, q), self.form_ty(rec, p));
        let was = std::mem::replace(&mut self.l.in_proof, true);
        let body = self.coerce(x, rec, q, rec, p);
        self.l.in_proof = was;
        let mut bs: Vec<Binder> = binders.iter().map(|b| Binder { mode: if b.mode == Mode::Explicit { Mode::Implicit } else { b.mode }, ..b.clone() }).collect();
        bs.push(Binder { mode: Mode::Inst, name: "of".into(), var, ty });
        Some(Slot { name: self.name(item, "of"), lean: show(level::item_mask(item).0).into(), kind: "opaque", levels: level::level_params(item), binders: bs, result, body: Body::Term(body), abbrev: false, instance: true, unfolding: vec![], mutual: 0 })
    }
    /// What c stands for tells its arguments, whatever is open.
    fn shows_all(&mut self, c: Name) -> bool {
        static KNOWN: LazyLock<RwLock<Map<Name, bool>>> = LazyLock::new(Default::default);
        if let Some(&r) = KNOWN.read().unwrap().get(&c) { return r }
        let r = self.aside(|t| {
            t.l.sites.loose = true;
            let ls = t.own(c).1;
            let (ty, v) = (t.cx.const_type(c, ls), t.cx.const_value(c, ls).unwrap());
            let xs = t.cx.open_pis(ty, 1, usize::MAX).0;
            let q = t.cx.beta(v, &xs);
            let q = t.unalias(q);
            let bs = env().binders(decl(c).ty);
            t.unclear(&xs, q, &|i| bs[i].1 == Bi::Inst).is_none()
        }).unwrap_or(false);
        KNOWN.write().unwrap().insert(c, r);
        r
    }
    /// An instance does not look up what its type shows.
    pub fn not_sought(&mut self, item: ItemId, s: &mut Sig) {
        let c = level::item_mask(item).0;
        if !instance(c) || !matches!(decl(c).kind, Kind::Thm(_) | Kind::Def(..)) { return }
        let was = std::mem::replace(&mut self.l.sites.loose, true);
        let _ = attempt(|| {
            let ls = self.own(item).1;
            let t = self.cx.const_type(c, ls);
            let (xs, r) = self.cx.open_pis(t, 1, s.params.len());
            let Some((_, plain, insts, _, false)) = self.class_at(r) else { return };
            let mut told = Set::default();
            self.l.sites.proofs = true;
            self.rigid(&plain, xs.len() as u32 + 1, &mut told);
            let mut taken: Set<E> = Set::default();
            self.l.sites.strict = true; taken.extend(&insts); self.rigid(&plain, xs.len() as u32 + 1, &mut taken); self.l.sites.strict = false;
            let (mut parts, mut todo): (Set<E>, Vec<E>) = (Set::default(), plain.clone());
            while let Some(e) = todo.pop() { if parts.insert(e) { self.cx.n(e).map(|x, _| { todo.push(x); x }); } }
            for (i, p) in s.params.iter_mut().enumerate() {
                // shown under a shut name, and about no part of the result, so that a look-up would not follow it
                if p.mode != Mode::Inst || !told.contains(&xs[i]) || taken.contains(&xs[i]) { continue }
                if matches!(p.kind, PK::Proof(_)) { PROOFS.write().unwrap().insert((base::item_name(item, "main"), p.name.clone())); continue }
                let t = self.cx.local_type(xs[i]);
                if self.class_at(t).is_none_or(|k| if k.4 { show(k.0) == "Decidable" } else { !k.1.iter().all(|a| parts.contains(a)) }) { p.mode = Mode::Implicit }
            }
        });
        (self.l.sites.loose, self.l.sites.proofs, self.l.sites.strict) = (was, false, false);
    }
    /// A concrete category is written at a use, since only it tells the types of maps; then it tells their instances and codes too.
    pub fn told_later(&mut self, item: ItemId, s: &mut Sig) {
        static CLASSES: LazyLock<Vec<Name>> = LazyLock::new(|| ["CategoryTheory.ConcreteCategory", "CategoryTheory.HasForget₂"].into_iter().filter_map(find).collect());
        let c = level::item_mask(item).0;
        if matches!(s.res, Res::Proof(_)) || matches!(decl(c).kind, Kind::Ctor { .. } | Kind::Rec(_)) || decl(c).aux_rec || decl(c).no_confusion || decl(c).matcher || !env().constants(decl(c).ty).iter().any(|k| CLASSES.contains(k)) { return }
        let ls = self.own(item).1;
        let t = self.cx.const_type(c, ls);
        let xs = self.cx.open_pis(t, 1, s.params.len()).0;
        for i in (0..xs.len()).rev() {
            let (f, ys) = self.cx.spine(self.cx.local_type(xs[i]));
            let Const(h, l) = self.cx.n(f) else { continue };
            if !CLASSES.contains(&h) || s.params[i].mode != Mode::Inst || !xs.iter().position(|&x| x == ys[2]).is_some_and(|j| s.params[j].mode == Mode::Implicit) { continue }
            let takes = self.use_sig(h, l).1.takes.clone();
            for (n, y) in ys.iter().enumerate().skip(2) {
                let Some(j) = xs.iter().position(|x| x == y) else { continue };
                let p = &mut s.params[j];
                if p.mode == Mode::Inst && !self.cx.is(self.cx.local_type(*y), "CategoryTheory.Category") { p.mode = Mode::Implicit }
                if takes[n] && p.mode == Mode::Implicit { p.code_mode = Mode::Implicit }
            }
        }
    }
    /// The locals that stand where an instance is wanted.
    fn as_instances(&mut self, ts: &[E]) -> Map<E, u32> {
        let (mut r, mut seen, mut todo): (Map<E, u32>, _, _) = (Map::default(), Set::default(), ts.to_vec());
        while let Some(e) = todo.pop() {
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            let (f, xs) = self.cx.spine(e);
            if let Const(c, _) = self.cx.n(f) {
                for (b, &x) in env().binders(decl(c).ty).iter().zip(&xs) { if b.1 == Bi::Inst { let h = self.cx.head(x); if let Local(..) = self.cx.n(h) { *r.entry(h).or_default() += 1 } } }
            } else if !matches!(self.cx.n(f), Local(..)) { self.cx.n(f).map(|x, _| { todo.push(x); x }); }
            todo.extend(xs);
        }
        r
    }
    /// The implicit binders that Lean takes for local instances: of a class, the last of their type, and used as such.
    pub fn local_instances(&mut self, c: Name, bs: &[(Name, Bi)], xs: &[E], r: E) -> Vec<bool> {
        let d = decl(c);
        let mut v = vec![false; xs.len()];
        if crate::note::row(c).is_some() || env().casts.contains(&c) && !show(c).contains(".cast_") || d.matcher || d.aux_rec || d.no_confusion || !matches!(d.kind, Kind::Thm(_) | Kind::Def(..) | Kind::Opaque(_) | Kind::Axiom) { return v }
        let tys: Vec<E> = xs.iter().map(|&x| self.cx.local_type(x)).collect();
        for i in 0..xs.len() {
            v[i] = matches!(bs[i].1, Bi::Implicit | Bi::Strict) && self.is_class(tys[i]) && !(0..xs.len()).any(|k| k != i && tys[k] == tys[i] && (bs[k].1 == Bi::Inst || k > i && bs[k].1 != Bi::Explicit));
        }
        if v.contains(&true) && d.proj.is_none() {
            let used = self.as_instances(&[&tys[..], &[r]].concat());
            let mut end = r;
            while self.cx.is(end, "Iff") { end = self.cx.spine(end).1[0] }
            let ends = if ["Eq", "HEq", "Ne", "LE.le", "LT.lt"].iter().any(|h| self.cx.is(end, h)) { self.cx.spine(end).1 } else { vec![] };
            // alone among those of its type; a σ-algebra may stand beside one that is used less
            let n = |i: usize| used.get(&xs[i]).copied().unwrap_or(0);
            let sigma = matches!(d.kind, Kind::Def(..) | Kind::Opaque(_)) && !instance(c) && !self.cx.is_prop(r);
            for i in 0..xs.len() {
                let most = (0..xs.len()).filter(|&k| k != i && tys[k] == tys[i]).map(n).max().unwrap_or(0);
                // what has many instances is read off the goal
                if v[i] && self.class_at(tys[i]).is_some_and(|k| matches!(show(k.0), "Decidable" | "Fintype" | "Invertible")) { v[i] = false }
                // a definition reads its σ-algebra off a later explicit argument, as in Lean
                if v[i] && sigma && self.cx.is(tys[i], "MeasurableSpace") && (i + 1..xs.len()).any(|k| bs[k].1 == Bi::Explicit && { let (f, ys) = self.cx.spine(tys[k]); matches!(self.cx.n(f), Const(h, _) if matches!(decl(h).kind, Kind::Ind(_))) && ys.contains(&xs[i]) }) { v[i] = false }
                v[i] &= n(i) > 0 && !ends.iter().rev().take(2).any(|&e| e == xs[i]) && (most == 0 || most < n(i) && self.cx.is(tys[i], "MeasurableSpace"))
            }
        }
        v
    }

    // Marks
    fn is_open(&mut self, c: Name, ls: Ls) -> bool {
        if !matches!(decl(c).kind, Kind::Def(..)) { return false }
        let i = level::resolve(&mut self.cx, c, ls).item;
        if let Some(row) = base::row(i, "main") { return row.open == "abbrev" && decl(c).proj.is_some() }
        crate::decl::open_by_mark(c) || if self.l.sites.loose { !sealed(c) || env().late.contains(&c) } else { self.open.is_some_and(|o| o.contains(&i)) }
    }
    /// The head as a signature sees it.
    pub fn open_whnf(&mut self, mut t: E) -> E {
        for _ in 0..200 {
            t = self.cx.whnf_core(t);
            let (f, xs) = self.cx.spine(t);
            match self.cx.n(f) {
                Const(c, ls) if self.is_open(c, ls) => { let v = self.cx.const_value(c, ls).unwrap(); t = self.cx.beta(v, &xs) }
                Proj(s, i, x) => {
                    let w = self.open_whnf(x);
                    if w == x { break }
                    let p = self.cx.mk(Proj(s, i, w));
                    let u = self.cx.apps(p, &xs);
                    let r = self.cx.whnf_core(u);
                    if r == u { return u }
                    t = r
                }
                _ => break,
            }
        }
        t
    }
    /// The head is a variable, or waits for one; and one of those below the level stands in it.
    fn flexible(&mut self, t: E, below: u32) -> bool {
        let (f, xs) = self.cx.spine(t);
        let waits = match self.cx.n(f) {
            Local(..) => true,
            Proj(_, _, x) => self.flexible(x, u32::MAX),
            Const(c, ls) => match &decl(c).kind {
                Kind::Rec(r) => xs.get(r.major()).is_some_and(|&m| { let m = self.open_whnf(m); self.flexible(m, u32::MAX) }),
                _ => self.computes(c, ls) && self.successor(t).is_none(),
            },
            _ => false,
        };
        if !waits || below == u32::MAX { return waits }
        let (mut todo, mut seen) = (vec![t], Set::default());
        while let Some(e) = todo.pop() {
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            if let Local(l, ..) = self.cx.n(e) { if l < below { return true } } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
        }
        false
    }
    /// A function of the base that unfolds.
    pub fn computes(&mut self, c: Name, ls: Ls) -> bool {
        if base::all(c).is_empty() || matches!(decl(c).kind, Kind::Ctor { .. } | Kind::Ind(_)) { return false }
        let i = level::resolve(&mut self.cx, c, ls).item;
        base::row(i, "main").is_some_and(|r| r.open == "abbrev") && self.sig(i).res == Res::Data
    }
    /// n, of n + a numeral.
    pub fn successor(&mut self, t: E) -> Option<E> {
        let xs = self.cx.spine(t).1;
        if !self.cx.is(t, "Nat.add") || xs.len() != 2 { return None }
        let k = self.open_whnf(xs[1]);
        matches!(self.cx.n(k), Nat(_)).then_some(xs[0])
    }
    /// The locals below the floor that a match with the terms tells; the nearest first.
    fn rigid(&mut self, ts: &[E], floor: u32, r: &mut Set<E>) {
        let (mut todo, mut seen): (std::collections::VecDeque<E>, Set<E>) = (ts.iter().copied().collect(), Set::default());
        while let Some(t) = todo.pop_front() {
            if seen.len() > 1500 { return }
            if self.cx.level(t) == 0 || !seen.insert(t) || self.cx.is_proof(t) && !(self.l.sites.proofs && matches!(self.cx.n(t), Local(..))) { continue }
            let t = self.open_whnf(t);
            let (f, xs) = self.cx.spine(t);
            match self.cx.n(f) {
                Local(l, ..) if l >= floor => todo.extend(xs),
                Local(..) => if xs.iter().all(|&x| matches!(self.cx.n(x), Local(l, ..) if l >= floor)) { r.insert(f); },
                Pi(a, b) | Lam(a, b) => {
                    if let Pi(..) = self.cx.n(f) { todo.push_back(a) }
                    let l = self.cx.above(&[t]).max(floor);
                    let x = self.cx.local(l, a, 0);
                    todo.push_back(self.cx.inst(b, &[x]));
                }
                Const(c, ls) if self.computes(c, ls) => todo.extend(self.successor(t)),
                Const(c, _) if !matches!(decl(c).kind, Kind::Rec(_)) => if !self.l.sites.strict || matches!(decl(c).kind, Kind::Ind(_) | Kind::Ctor { .. }) { todo.extend(xs) },
                _ => {}
            }
        }
    }
    /// A class at its arguments: those that are no instances, the instances, those whose code is taken, and whether it stood behind a Π.
    fn class_at(&mut self, mut t: E) -> Option<(Name, Vec<E>, Vec<E>, Vec<E>, bool)> {
        let mut bound = false;
        loop {
            t = self.as_type(t);
            let Pi(a, b) = self.cx.n(t) else { break };
            let l = self.cx.above(&[t]);
            let x = self.cx.local(l, a, 0);
            t = self.cx.inst(b, &[x]);
            bound = true;
        }
        let (f, args) = self.cx.spine(t);
        let Const(k, ls) = self.cx.n(f) else { return None };
        let s = self.use_sig(k, ls).1;
        let (mut plain, mut insts, mut coded) = (vec![], vec![], vec![]);
        for (i, a) in args.into_iter().enumerate() {
            let a = self.open_whnf(a);
            if s.takes.get(i) == Some(&true) { coded.push(a) }
            if s.params.get(i).is_some_and(|p| p.mode == Mode::Inst) { insts.push(a) } else { plain.push(a) }
        }
        Some((k, plain, insts, coded, bound))
    }
    /// Why the part of the item takes no mark.
    fn unfit(&mut self, item: ItemId, coded: bool) -> Option<&'static str> {
        let (c, ls) = self.own(item);
        let sig = self.sig(item);
        let t = self.cx.const_type(c, ls);
        let (mut xs, mut r) = self.cx.open_pis(t, 1, sig.params.len());
        let inst = |i: usize| sig.params.get(i).is_some_and(|p| p.mode == Mode::Inst);
        if coded {
            let f = self.cx.mk(Const(c, ls));
            let e = self.cx.apps(f, &xs);
            // no look-up finds the codes of a bundle's family
            if self.is_open(c, ls) { let w = self.open_whnf(e); return (!self.cx.is(w, "CategoryTheory.Bundled") || !xs.is_empty()).then_some("open type") }
            if let Kind::Ind(_) = decl(c).kind { return None }
            r = self.open_whnf(e);
            if self.flexible(r, u32::MAX) { return Some("synonym") }
            self.l.sites.proofs = true;
            return self.untold(&xs, &[r], &inst).or_else(|| self.hidden_level(c, ls, &xs, r, &inst));
        }
        loop {
            r = self.as_type(r);
            let Pi(a, b) = self.cx.n(r) else { break };
            let l = self.cx.above(&[r, *xs.last().unwrap_or(&r)]);
            let x = self.cx.local(l, a, 0);
            xs.push(x);
            r = self.cx.inst(b, &[x]);
        }
        if self.cx.head_const(r).is_none() { return Some("argument") }
        if !self.is_class(r) { return Some("class") }
        if let Res::Proof(mut s) = sig.res { while let Shape::Pi(_, b) = self.shape(s) { s = b } if self.shape(s) != Shape::Rec && !self.cx.is(r, "Nonempty") { return Some("form") } }
        self.l.sites.proofs = true;
        let why = self.unclear(&xs, r, &inst).or_else(|| self.hidden_level(c, ls, &xs, r, &inst));
        why
    }
    /// A level of c that neither the result nor the type of a plain argument shows.
    fn hidden_level(&mut self, c: Name, ls: Ls, xs: &[E], r: E, inst: &dyn Fn(usize) -> bool) -> Option<&'static str> {
        let mut todo: Vec<E> = (0..xs.len()).filter(|&i| !inst(i)).map(|i| self.cx.local_type(xs[i])).chain([r]).collect();
        let (mut shown, mut seen): (Set<Name>, Set<E>) = Default::default();
        while let Some(e) = todo.pop() {
            if !seen.insert(e) { continue }
            let here = match self.cx.n(e) { Const(_, l) => self.cx.ls(l), Sort(l) => vec![l], n => { n.map(|x, _| { todo.push(x); x }); continue } };
            for mut l in here { while let LN::Succ(k) = self.cx.ln(l) { l = k } if let LN::Param(u) = self.cx.ln(l) { shown.insert(u); } }
        }
        decl(c).levels.iter().zip(self.cx.ls(ls)).any(|(u, l)| !self.cx.is_zero(l) && !shown.contains(u)).then_some("level")
    }
    /// The type that stands for t: a proposition's record is not unfolded.
    pub fn as_type(&mut self, t: E) -> E { if self.has_form(t) { self.unalias(t) } else { self.open_whnf(t) } }
    /// Why a match with the class r at its arguments does not serve.
    fn unclear(&mut self, xs: &[E], r: E, inst: &dyn Fn(usize) -> bool) -> Option<&'static str> {
        let (f, args) = self.cx.spine(r);
        let Const(k, _) = self.cx.n(f) else { return Some("argument") };
        for (b, &a) in env().binders(decl(k).ty).iter().zip(&args) {
            if b.1 == Bi::Inst { continue }
            let below = self.cx.above(&[r, *xs.last().unwrap_or(&r)]);
            let (mut a, mut l) = (a, below);
            while let Lam(d, b) = self.cx.n(a) { let x = self.cx.local(l, d, 0); l += 1; a = self.cx.inst(b, &[x]) }
            if let Local(..) = self.cx.n(self.cx.head(a)) { continue }
            let mut w = self.open_whnf(a);
            while let Lam(d, b) = self.cx.n(w) { let x = self.cx.local(l, d, 0); l += 1; let b = self.cx.inst(b, &[x]); w = self.open_whnf(b) }
            if self.flexible(w, below) { return Some("synonym") }
        }
        self.untold(xs, &args, inst)
    }
    fn untold(&mut self, xs: &[E], ts: &[E], inst: &dyn Fn(usize) -> bool) -> Option<&'static str> {
        let (mut told, floor) = (Set::default(), self.cx.above(xs));
        self.rigid(ts, floor, &mut told);
        for i in (0..xs.len()).rev() { if told.contains(&xs[i]) && !inst(i) { let t = self.cx.local_type(xs[i]); self.rigid(&[t], floor, &mut told) } }
        (0..xs.len()).any(|i| !inst(i) && !told.contains(&xs[i])).then_some("open")
    }
}
/// Sets the marks of an item's slots.
pub fn mark(tr: &mut Tr, item: ItemId, slots: &mut [Slot]) {
    if tr.open.is_none() { return }
    let c = level::item_mask(item).0;
    let members: Vec<ItemId> = match &decl(c).kind {
        Kind::Ind(i) => { let ls = tr.own(item).1; i.all.iter().map(|&t| level::resolve(&mut tr.cx, t, ls).item).collect() }
        _ => vec![item],
    };
    for s in slots {
        if matches!(s.body, Body::Record(_) | Body::Data { .. }) || s.mutual != 0 || s.kind == "aux" || s.instance { continue }
        let coded = members.iter().find(|&&m| s.name.contains("-coded") && s.name == base::item_name(m, "coded"));
        // a code of a proposition would let Π_encodes fit where →_encodes does
        if coded.is_some_and(|&m| tr.sig(m).res == Res::Pred) { continue }
        if coded.is_none() && !(instance(c) && s.name == base::item_name(item, "main")) { continue }
        let barred = { let t = NOINST.read().unwrap(); t.contains(&s.name) || coded.is_none() && t.contains(show(c)) };
        let why = if barred { Some("table") } else { tr.apart(|t| t.unfit(*coded.unwrap_or(&item), coded.is_some())).unwrap_or(Some("failure")) };
        let why = why.filter(|_| barred || !MARK.contains(&*s.name));
        s.instance = why.is_none();
        if let Some(w) = why { UNMARKED.write().unwrap().insert(s.name.clone(), w); }
    }
}
pub static UNMARKED: LazyLock<RwLock<Map<String, &'static str>>> = LazyLock::new(Default::default);

/// The call of the projection function that a node was made of. Its arguments are exact terms.
pub fn call_of(tr: &mut Tr, a: A) -> Option<A> {
    if let Some(&r) = tr.l.o.full.get(&a) { return (r != NONE).then_some(r) }
    let site = *tr.l.sites.at.get(&a)?;
    let r = aside(tr, |tr| {
        let (Site::Data(e, ..) | Site::Proof(e, ..)) = site;
        let (c, e) = tr.as_function(e)?;
        let Const(_, ls) = tr.cx.n(tr.cx.head(e)) else { unreachable!() };
        if !callable(c) || level::resolve(&mut tr.cx, c, ls).item == tr.l.item { return None }
        // plain arguments are taken as they stand: they may have been translated in another way
        let (n, sig) = (decl(c).proj.unwrap().params + 1, tr.use_sig(c, ls).1);
        if let (Site::Data(_, Want::Val, proof), true) = (site, sig.least() <= n && sig.res != Res::Former) {
            let (mut h, mut ys) = (a, vec![]);
            while let AN::App(f, y) = tr.l.o.n(h) { ys.push(y); h = f }
            let (f, xs) = tr.cx.spine(e);
            if let (AN::Proj(x, _), true) = (tr.l.o.n(h), ys.len() + n == xs.len()) {
                let e = tr.cx.apps(f, &xs[..n]);
                (tr.l.sites.call, tr.l.in_proof) = (Some(e), proof);
                let r = tr.apply(e, Want::Val);
                let r = match tr.l.o.n(r) { AN::Named(g, m, l, _) => tr.l.o.mk(AN::Named(g, m, l, x)), AN::App(g, _) => tr.l.o.app(g, x), _ => return None };
                ys.reverse();
                return Some(tr.l.o.apps(r, &ys));
            }
        }
        tr.l.sites.call = Some(e);
        Some(match site {
            Site::Data(_, want, proof) => { tr.l.in_proof = proof; tr.apply(e, want) }
            Site::Proof(_, p, s) => { tr.l.in_proof = true; let (t, s1, p1) = tr.infer_new(e); tr.coerce(t, s1, p1, s, p) }
        })
    }).filter(|&r| r != a);
    tr.l.o.full.insert(a, r.unwrap_or(NONE));
    r
}
/// It is made of variables and marked names.
fn looks(tr: &mut Tr, a: A) -> bool {
    if let Some(&r) = tr.l.sites.looks.get(&a) { return r }
    let marked = |n: &str| crate::pretty::tele(n).is_some_and(|t| t.instance);
    // a law that is an instance, stored as a code
    if !matches!(tr.l.o.n(a), AN::Proj(..)) && tr.site_fn(a).is_some_and(|c| marked(&base::item_name(c, "main"))) { if let Some(b) = call_of(tr, a) { let r = looks(tr, b); tr.l.sites.looks.insert(a, r); return r } }
    let (mut h, mut xs, mut ls) = (a, vec![], vec![]);
    loop { match tr.l.o.n(h) { AN::App(f, x) => { xs.push((false, x)); h = f } AN::Named(f, m, l, x) => { xs.push((m == Mode::Inst, x)); ls.push(l); h = f } _ => break } }
    if let AN::Global(g, _) = tr.l.o.n(h) { let mut k = 0; let mut y = a; for x in &mut xs { if let AN::Named(f, ..) = tr.l.o.n(y) { x.0 &= !crate::pretty::said(tr.l.o.text(g), tr.l.o.text(ls[k])); k += 1; y = f } else if let AN::App(f, _) = tr.l.o.n(y) { y = f } } }
    let r = match tr.l.o.n(h) {
        AN::Var(_) => true,
        AN::Lam(_, b) => xs.is_empty() && { let y = plain(tr, b); looks(tr, y) },
        // the code in a bundle that is a variable is brought by a let
        AN::Proj(mut x, l) if tr.l.o.text(l) == "coded" => { while let AN::Proj(y, _) = tr.l.o.n(x) { x = y } matches!(tr.l.o.n(x), AN::Var(_)) }
        AN::Proj(x, _) => xs.is_empty() && tr.site_fn(a).is_some_and(|c| marked(&base::item_name(c, "main"))) && looks(tr, x),
        AN::Global(g, _) => marked(tr.l.o.text(g)) && xs.iter().all(|x| !x.0 || { let y = plain(tr, x.1); looks(tr, y) }) || match tr.l.o.text(g) {
            "El-coded'" => true,
            "Π_coded'" | "Σ_coded'" => xs.len() == 4 && xs[..2].iter().all(|x| { let y = plain(tr, x.1); looks(tr, y) }),
            "Prod-coded" => xs.iter().all(|x| !x.0 || { let y = plain(tr, x.1); looks(tr, y) }),
            _ => false,
        },
        _ => false,
    };
    tr.l.sites.looks.insert(a, r);
    r
}
impl Tr {
    /// Matches the pattern p, over the locals ys and its own levels, with t. Instances that are built need not fit: the types are compared later.
    fn fits_via(&mut self, p: E, t: E, ys: &[E], m: &mut Map<E, E>, lv: &mut Map<Name, L>) -> bool {
        if ys.contains(&p) { m.entry(p).or_insert(t); return true }
        let ((f, xs), (g, zs)) = (self.cx.spine(p), self.cx.spine(t));
        let Const(c, l) = self.cx.n(f) else { return true };
        match self.cx.n(g) {
            Const(k, l2) if c == k && xs.len() == zs.len() => {
                for (a, b) in self.cx.ls(l).into_iter().zip(self.cx.ls(l2)) { if let LN::Param(u) = self.cx.ln(a) { lv.entry(u).or_insert(b); } }
                xs.iter().zip(&zs).all(|(&a, &b)| self.fits_via(a, b, ys, m, lv))
            }
            _ if decl(c).instance || decl(c).proj.is_some() => true,
            Const(k, l2) if self.is_open(k, l2) => { let v = self.cx.const_value(k, l2).unwrap(); let t = self.cx.beta(v, &zs); self.fits_via(p, t, ys, m, lv) }
            _ => false,
        }
    }
    /// A shortcut of the type dom.
    fn via(&mut self, dom: E, e: E, skip: usize) -> Option<E> {
        let dom = self.unalias(dom);
        let (mut parts, mut todo) = (vec![], vec![e]);
        while let Some(x) = todo.pop() {
            let (f, xs) = self.cx.spine(x);
            if x != e && !parts.contains(&x) { parts.push(x) }
            if let (Const(c, _), true) = (self.cx.n(f), parts.len() < 40) { todo.extend(env().binders(decl(c).ty).iter().zip(xs).filter(|(b, y)| b.1 == Bi::Inst && self.cx.loose(*y) == 0).map(|x| x.1)) }
        }
        let here = decl(level::item_mask(self.l.item).0).module;
        'via: for &v in VIAS.get()?.get(&self.cx.head_const(dom)?)?.iter().skip(skip).take(1) {
            if decl(v).module > here || decl(v).module == here && { let (ds, me) = (&env().modules[here as usize].decls, level::item_mask(self.l.item).0); ds.iter().position(|&d| d == v || d == me).is_none_or(|k| ds[k] == me) } { continue }
            if show(v) == "Nat.instNeZeroSucc" {
                let n = *self.cx.spine(dom).1.last()?;
                let n = self.open_whnf(n);
                let below = match self.successor(n) { Some(_) => self.cx.quiet(|k| k.nat_shape(n))?.0, None => { let Nat(k) = self.cx.n(n) else { return None }; let k = self.cx.nats[k as usize].pred()?; self.cx.nat(k) } };
                let (f, one) = (self.cx.konst(v, &[]), self.successor(n).filter(|_| { let k = self.cx.spine(n).1[1]; let k = self.open_whnf(k); matches!(self.cx.n(k), Nat(k) if self.cx.nats[k as usize].small() == Some(1)) }));
                return Some(self.cx.app(f, one.unwrap_or(below)));
            }
            let ls: Vec<L> = decl(v).levels.iter().map(|&u| self.cx.lmk(LN::Param(u))).collect();
            let (ls, above) = (self.cx.levels(&ls), self.cx.above(&[dom]));
            let t = self.cx.const_type(v, ls);
            let (ys, r) = self.cx.open_pis(t, above, usize::MAX);
            let (mut m, mut lv) = Default::default();
            if !self.fits_via(r, dom, &ys, &mut m, &mut lv) { continue }
            let Some(ls) = decl(v).levels.iter().map(|u| lv.get(u).copied()).collect::<Option<Vec<L>>>() else { continue };
            // what the type does not show is taken from the instances in the term
            let (f, l) = (self.cx.konst(v, &ls), self.cx.levels(&ls));
            let (mut t, mut xs) = (self.cx.const_type(v, l), vec![]);
            for y in &ys {
                let Pi(d, b) = self.cx.n(t) else { unreachable!() };
                let d = self.cx.inst(d, &xs);
                let Some(x) = m.get(y).copied().or_else(|| parts.iter().copied().find(|&x| { let u = self.cx.quiet(|k| k.infer(x)); self.cx.quiet(|k| k.bounded(20_000, |k| k.defeq(u, d))) == Some(true) })) else { continue 'via };
                xs.push(x);
                t = b
            }
            return Some(if decl(v).instance { self.cx.apps(f, &xs) } else { let w = self.cx.const_value(v, l)?; self.cx.beta(w, &xs) });
        }
        None
    }
    /// The instance is built over a record that is written out.
    fn over_literal(&mut self, x: E) -> bool {
        let (f, xs) = self.cx.spine(x);
        match self.cx.n(f) {
            Const(c, _) => matches!(decl(c).kind, Kind::Ctor { .. }) || env().binders(decl(c).ty).iter().zip(&xs).any(|(b, &y)| b.1 == Bi::Inst && self.over_literal(y)),
            Proj(_, _, y) => self.over_literal(y),
            _ => false,
        }
    }
    /// One step toward an instance as a look-up builds it.
    fn unfold_instance(&mut self, e: E, proof: bool) -> Option<E> {
        let (f, xs) = self.cx.spine(e);
        match self.cx.n(f) {
            Lam(t, b) if xs.is_empty() => {
                let l = self.cx.above(&[e]);
                let x = self.cx.local(l, t, 0);
                let b = self.cx.inst(b, &[x]);
                let b = self.unfold_instance(b, proof)?;
                let b = self.cx.abstr(b, &[x]);
                Some(self.cx.remk(e, Lam(t, b)))
            }
            Lam(..) => Some(self.cx.beta(f, &xs)),
            Let(_, v, b) => { let b = self.cx.inst(b, &[v]); Some(self.cx.beta(b, &xs)) }
            Proj(s, i, x) => { let x = self.unfold_instance(x, proof)?; let p = self.cx.mk(Proj(s, i, x)); let p = self.cx.apps(p, &xs); Some(self.cx.quiet(|k| k.whnf_core(p))) }
            Const(c, ls) => match &decl(c).kind {
                &Kind::Ctor { ind, params, fields, .. } if xs.len() == params + fields && fields > 0 => {
                    // the record of the fields of x
                    let mut of = None;
                    for (i, &y) in xs[params..].iter().enumerate() {
                        if self.cx.is_proof(y) && !proof { continue }
                        let mut y = y;
                        // through the heterogeneous operations
                        for _ in 0..3 {
                            let mut b = y;
                            while let Lam(_, c) = self.cx.n(b) { b = c }
                            if !self.cx.head_const(b).is_some_and(|p| decl(p).proj.is_some_and(|q| q.class) && PROJS.get(&(ind, i as u32)) != Some(&p)) { break }
                            y = self.unfold_instance(y, false)?
                        }
                        while let Lam(_, b) = self.cx.n(y) {
                            let mut b = b;
                            let mut n = 0;
                            while let Lam(_, c) = self.cx.n(b) { b = c; n += 1 }
                            for k in 0..=n { let App(g, z) = self.cx.n(b) else { return None }; if self.cx.n(z) != Var(k) { return None } b = g }
                            if self.cx.loose(b) > 0 { return None }
                            y = b
                        }
                        let (g, ys) = self.cx.spine(y);
                        let x = match self.cx.n(g) {
                            Proj(s, k, x) if s == ind && k as usize == i && ys.is_empty() => x,
                            Const(p, _) if PROJS.get(&(ind, i as u32)) == Some(&p) && ys.len() == params + 1 => ys[params],
                            _ => return None,
                        };
                        if of.is_some_and(|o| o != x) { return None }
                        of = Some(x)
                    }
                    of
                }
                _ if decl(c).proj.is_some() => {
                    let p = decl(c).proj.unwrap();
                    let x = *xs.get(p.params)?;
                    if matches!(self.cx.head_const(x).map(|k| &decl(k).kind), Some(Kind::Ctor { .. })) { let ys = self.cx.spine(x).1; return Some(self.cx.beta(*ys.get(p.params + p.index)?, &xs[p.params + 1..])) }
                    let y = self.unfold_instance(x, proof)?;
                    Some(self.cx.apps(f, &[&xs[..p.params], &[y], &xs[p.params + 1..]].concat()))
                }
                Kind::Thm(v) if proof && (is_aux_proof(c) || decl(c).instance) && env().size(*v) < 400 => { let v = self.cx.const_value(c, ls)?; Some(self.cx.beta(v, &xs)) }
                Kind::Def(v, _) if env().size(*v) < 200 && base::all(c).is_empty() && self.is_open(c, ls) => { let v = self.cx.const_value(c, ls)?; Some(self.cx.beta(v, &xs)) }
                _ => None,
            },
            _ => None,
        }
    }
}
/// Runs f, which may translate more, and puts the state back.
fn aside(tr: &mut Tr, f: impl FnOnce(&mut Tr) -> Option<A>) -> Option<A> {
    let (m, flags, was, aux) = (tr.cx.mark(), (tr.cx.k.mode, tr.cx.k.eager, tr.cx.k.proofs), (tr.l.in_proof, tr.l.sites.call, tr.l.sites.frozen), tr.l.aux.len());
    tr.l.sites.frozen = true;
    let r = attempt(|| f(tr)).ok().flatten();
    (tr.cx.k.mode, tr.cx.k.eager, tr.cx.k.proofs) = flags;
    (tr.l.in_proof, tr.l.sites.call, tr.l.sites.frozen) = was;
    tr.cx.k.trail.truncate(m);
    tr.l.give_up(aux);
    r
}
/// The same, if no shut name has to unfold for it.
fn softly(tr: &mut Tr, f: impl FnOnce(&mut Tr) -> Option<A>) -> Option<A> {
    aside(tr, |tr| { let m = tr.cx.mark(); let r = f(tr)?; let t = tr.cx.take(m); (!tr.cx.shut_names(t).iter().any(|&c| sealed(c))).then_some(r) })
}
/// A family among its arguments is not found, and no let can bring what stands under its λ.
fn under_lam(tr: &mut Tr, mut a: A) -> bool {
    while let AN::App(f, x) | AN::Named(f, _, _, x) = tr.l.o.n(a) {
        if let (AN::Named(_, Mode::Inst, ..), AN::Lam(v, b)) = (tr.l.o.n(a), tr.l.o.n(x)) { let mut todo = vec![b]; while let Some(y) = todo.pop() { if matches!(tr.l.o.n(y), AN::Proj(z, l) if tr.l.o.text(l) == "coded" && tr.l.o.variables(&[z]).contains(&v)) { return true } if let AN::Named(g, m, _, z) = tr.l.o.n(y) { todo.push(g); if m == Mode::Inst { todo.push(z) } } } }
        a = f
    }
    false
}
/// Its head has the mark; what lies below may be brought by a let.
fn headed(tr: &Tr, mut a: A) -> bool {
    while let AN::App(f, _) | AN::Named(f, ..) = tr.l.o.n(a) { a = f }
    matches!(tr.l.o.n(a), AN::Global(g, _) if crate::pretty::tele(tr.l.o.text(g)).is_some_and(|t| t.instance))
}
/// Before the slots are complete: would a look-up find it, as it stands or written anew?
pub fn is_found(tr: &mut Tr, a: A) -> bool {
    let was = std::mem::replace(&mut tr.l.sites.frozen, true);
    let r = attempt(|| { let b = plain(tr, a); looks(tr, b) }).unwrap_or(true);
    tr.l.sites.frozen = was;
    r
}
pub fn forget(tr: &mut Tr) { tr.l.sites.plain.clear(); tr.l.sites.looks.clear() }
fn plain(tr: &mut Tr, a: A) -> A {
    if let Some(&h) = tr.l.sites.named.get(&a) { return h }
    if looks(tr, a) && !tr.l.sites.args.get(&a).is_some_and(|x| tr.cx.level(x.0) == 0 && tr.cx.is(x.0, "NormedSpace.complexToReal")) { return a }
    if let Some(&r) = tr.l.sites.plain.get(&a) { return r }
    if let Some(&(e, was)) = tr.l.sites.codes.get(&a) {
        tr.l.sites.plain.insert(a, a);
        let r = softly(tr, |tr| {
            let (f, xs) = tr.cx.spine(e);
            let Const(c, ls) = tr.cx.n(f) else { return None };
            if !base::all(c).is_empty() || !tr.is_open(c, ls) { return None }
            let e = if decl(c).proj.is_some() { tr.unfold_instance(e, false)? } else { let v = tr.cx.const_value(c, ls)?; tr.cx.beta(v, &xs) };
            tr.l.in_proof = was;
            let b = tr.code(e);
            let b = plain(tr, b);
            ((looks(tr, b) || headed(tr, b)) && !under_lam(tr, b)).then_some(b)
        }).unwrap_or(a);
        tr.l.sites.plain.insert(a, r);
        return r;
    }
    let Some(&(mut e, dom, kind, was)) = tr.l.sites.args.get(&a) else { return a };
    tr.l.sites.plain.insert(a, a);
    let some = tr.cx.head_const(dom).map_or(0, |_| { let d = tr.unalias(dom); tr.cx.head_const(d).and_then(|k| VIAS.get()?.get(&k)).map_or(0, |v| v.len()) });
    let short = (0..some).find_map(|k| softly(tr, |tr| {
        let v = tr.via(dom, e, k)?;
        let b = if let PK::Proof(s) = kind { tr.l.in_proof = true; tr.check(v, dom, s) } else {
            let m = tr.cx.mark();
            if !tr.soft(v, e) { return None }
            let t = tr.cx.take(m);
            if tr.cx.shut_names(t).iter().any(|&c| sealed(c)) { return None }
            tr.l.in_proof = was;
            tr.data_arg(v, dom)
        };
        (looks(tr, b) || headed(tr, b) && !headed(tr, a)).then_some(b)
    }));
    let short = short.or_else(|| softly(tr, |tr| {
        let PK::Proof(s) = kind else { return None };
        if tr.shape(s) != Shape::Rec { return None }
        let q = tr.behind(dom)?;
        let Const(c, ls) = tr.cx.n(tr.cx.head(dom)) else { return None };
        let u = tr.use_sig(c, ls).0;
        if u.item == tr.l.item { return None }
        tr.l.in_proof = true;
        let b = tr.check(e, q, s);
        tr.l.sites.args.entry(b).or_insert((e, q, kind, was));
        let b = plain(tr, b);
        if !looks(tr, b) { return None }
        let (mut t, mut xs) = (tr.form_ty(s, dom), vec![]);
        loop { match tr.l.o.n(t) { AN::App(f, x) => { xs.push((Mode::Explicit, x)); t = f } AN::Named(f, m, _, x) => { xs.push((m, x)); t = f } _ => break } }
        let (mut f, sig) = (tr.global(&u, "of"), tr.use_sig(c, ls).1);
        for (p, &k) in sig.params.iter().zip(&sig.takes) {
            for n in [Some(&p.name), k.then_some(&p.code)].into_iter().flatten() { let (m, x) = xs.pop()?; f = tr.l.o.named(f, if m == Mode::Explicit { Mode::Implicit } else { m }, n, x) }
        }
        let f = tr.l.o.named(f, Mode::Inst, "of", b);
        looks(tr, f).then_some(f)
    }));
    if let Some(b) = short { tr.l.sites.plain.insert(a, b); return b }
    let r = softly(tr, |tr| {
        for _ in 0..6 {
            e = tr.unfold_instance(e, kind != PK::Data)?;
            tr.l.in_proof = was;
            let m = tr.cx.mark();
            let b = if let PK::Proof(s) = kind { tr.l.in_proof = true; tr.check(e, dom, s) } else { let t = tr.cx.infer(e); if !tr.soft(t, dom) { return None } tr.data_arg(e, dom) };
            let t = tr.cx.take(m);
            if kind == PK::Data && tr.cx.shut_names(t).iter().any(|&c| sealed(c)) { return None }
            tr.cx.push(t);
            if looks(tr, b) { return Some(b) }
        }
        None
    }).unwrap_or(a);
    tr.l.sites.plain.insert(a, r);
    r
}
/// What calls has made of a.
pub fn called(tr: &Tr, a: A) -> Option<A> { tr.l.sites.done.get(&a).copied() }
pub fn calls(tr: &mut Tr, a: A) -> A {
    if a == NONE { return a }
    if let Some(&r) = tr.l.sites.done.get(&a) { return r }
    deep();
    let marked = tr.site_fn(a).is_some_and(|c| instance(c) && crate::pretty::tele(&base::item_name(c, "main")).is_some_and(|t| t.instance));
    let (was, a) = (a, if marked { a } else { crate::rec::proof_at(tr, a) });
    if a != was { tr.l.rec.busy.insert(was); }
    let wanted = tr.site_fn(a).is_some_and(|c| if instance(c) { callable(c) && !(matches!(tr.l.o.n(a), AN::Proj(..)) && UNMARKED.read().unwrap().contains_key(&base::item_name(c, "main"))) && { let s = tr.sig(c); s.params.iter().zip(&s.takes).map(|(p, &k)| (p.mode == Mode::Inst) as u32 + (k && p.code_mode == Mode::Inst) as u32).sum::<u32>() > 1 || !matches!(tr.l.o.n(a), AN::Proj(..)) } } else { match tr.l.sites.at[&a] { Site::Proof(_, _, s) => s != EL && !(matches!(tr.l.o.n(a), AN::Proj(..)) && env().binders(decl(c).ty).len() > decl(c).proj.unwrap().params + 1), Site::Data(_, Want::Ty, _) if crate::note::typed(c) => true, _ => { let p = decl(c).proj.unwrap(); p.class || env().binders(decl(c).ty)[p.params + 1..].iter().any(|b| b.1 != Bi::Explicit) } } });
    let from = if wanted { let (Site::Data(e, ..) | Site::Proof(e, ..)) = tr.l.sites.at[&a]; tr.cx.head(e) } else { 0 };
    let wanted = wanted && (matches!(tr.l.sites.at[&a], Site::Data(..)) || !tr.l.sites.heads.contains(&from)) && tr.l.sites.busy.insert(a);
    if wanted { tr.l.sites.heads.push(from) }
    let wanted_at = a;
    let a = if wanted { computed(tr, a).filter(|&b| bound(tr, b)).map_or(a, |b| calls(tr, b)) } else { a };
    if a != wanted_at { tr.l.sites.heads.pop(); tr.l.sites.busy.remove(&wanted_at); tr.l.rec.busy.remove(&was); tr.l.sites.done.insert(was, a); return a }
    let b = if wanted { call_of(tr, a).filter(|&b| bound(tr, b)).unwrap_or(a) } else if tr.l.sites.codes.contains_key(&a) && a != tr.l.sites.root { Some(plain(tr, a)).filter(|&b| b == a || bound(tr, b)).unwrap_or(a) } else { a };
    fn list(tr: &mut Tr, l: List) -> List { let xs: Vec<A> = tr.l.o.lists[l as usize].clone().into_iter().map(|x| calls(tr, x)).collect(); tr.l.o.list(&xs) }
    let n = match tr.l.o.n(b) {
        AN::App(f, x) => {
            // El (M.IsBase B) is written IsBase M B: note.rs takes the form of the call. Not in helpers, whose codes are looked up.
            let helper = |c: Name| is_aux_proof(c) || decl(c).matcher || decl(c).aux_rec || matches!(decl(c).kind, Kind::Rec(..)) || show(c).contains("match_");
            let field = !helper(level::item_mask(tr.l.item).0) && matches!(tr.l.o.n(f), AN::Global(g, _) if tr.l.o.text(g) == "El") && matches!(tr.l.o.n(x), AN::App(..)) && tr.site_fn(x).is_some_and(|c| decl(c).proj.is_some_and(|p| !p.class) && light(c) && c != level::item_mask(tr.l.item).0 && structure(c) != level::item_mask(tr.l.item).0);
            let x = if field { call_of(tr, x).filter(|&b| bound(tr, b)).unwrap_or(x) } else { x };
            let f = calls(tr, f);
            AN::App(f, calls(tr, x))
        }
        AN::Named(f, k, s, x) => {
            let y = if k == Mode::Inst { plain(tr, x) } else { x };
            let y = if y == x || bound(tr, y) { y } else { x };
            let f = calls(tr, f);
            AN::Named(f, k, s, calls(tr, y))
        }
        AN::Lam(v, x) => AN::Lam(v, calls(tr, x)),
        AN::TLam(v, t, x) => { let t = calls(tr, t); AN::TLam(v, t, calls(tr, x)) }
        AN::Pi(k, v, t, x) => { let t = calls(tr, t); AN::Pi(k, v, t, calls(tr, x)) }
        AN::Sigma(v, t, x) => { let t = calls(tr, t); AN::Sigma(v, t, calls(tr, x)) }
        AN::Let(v, t, e, x) => { let (t, e) = (calls(tr, t), calls(tr, e)); AN::Let(v, t, e, calls(tr, x)) }
        AN::Ann(t, x) => { let t = calls(tr, t); AN::Ann(t, calls(tr, x)) }
        AN::Proj(x, l) => AN::Proj(calls(tr, x), l),
        AN::Record(l, xs) => AN::Record(l, list(tr, xs)),
        AN::Tuple(xs) => AN::Tuple(list(tr, xs)),
        AN::Coe(v, xs) => AN::Coe(v, list(tr, xs)),
        AN::Unfold(k, x) => AN::Unfold(k, calls(tr, x)),
        AN::Mark(k, x) => AN::Mark(k, calls(tr, x)),
        AN::Inst(v, x) => AN::Inst(v, calls(tr, x)),
        AN::Elim(x, ms, cs) => { let x = calls(tr, x); let ms = list(tr, ms); AN::Elim(x, ms, list(tr, cs)) }
        AN::Case(c, s, x) => AN::Case(c, s, calls(tr, x)),
        AN::Raw(s, xs) => AN::Raw(s, list(tr, xs)),
        n => n,
    };
    let r = tr.l.o.mk(n);
    if wanted { tr.l.sites.busy.remove(&a); tr.l.sites.heads.pop(); }
    if a != was { tr.l.rec.busy.remove(&was); }
    tr.l.sites.done.insert(was, r);
    r
}
/// An operation at an instance that is written out is what the record has for it.
fn computed(tr: &mut Tr, a: A) -> Option<A> {
    let Site::Data(e, Want::Val, proof) = *tr.l.sites.at.get(&a)? else { return None };
    let (f, xs) = tr.cx.spine(e);
    let Const(c, _) = tr.cx.n(f) else { return None };
    let p = decl(c).proj.filter(|p| p.class && !instance(c))?;
    if !tr.over_literal(xs[p.params]) { return None }
    softly(tr, |tr| {
        let mut e = e;
        for _ in 0..12 {
            e = tr.unfold_instance(e, false)?;
            let h = tr.cx.head(e);
            let more = match tr.cx.n(h) { Lam(..) => h != e, Proj(..) => true, Const(k, _) => decl(k).proj.is_some_and(|q| q.class && tr.cx.spine(e).1.get(q.params).copied().is_some_and(|x| tr.over_literal(x))), _ => false };
            if !more { tr.l.in_proof = proof; let b = tr.val(e); return (tr.l.o.tree(b) <= tr.l.o.tree(a)).then_some(b) }
        }
        None
    })
}
fn bound(tr: &Tr, a: A) -> bool { tr.l.sites.missing.is_empty() || tr.l.o.variables(&[a]).is_disjoint(&tr.l.sites.missing) }
/// The slot with calls.
pub fn slot(tr: &mut Tr, s: &Slot) -> Slot {
    let missing: Set<V> = tr.l.vars.iter().filter(|(k, v)| k.1 && !s.binders.iter().any(|b| b.var == **v)).map(|x| *x.1).collect();
    if missing != tr.l.sites.missing { tr.l.sites.missing = missing; tr.l.sites.done.clear() }
    let part = |tr: &mut Tr, body: bool| if !tr.l.rec.proofs.is_empty() { tr.l.sites.done.clear(); tr.l.rec.slot = (s.name.clone(), if body { s.unfolding.clone() } else { vec![] }, true, !(body && matches!(s.kind, "thm" | "aux"))); tr.l.rec.here = true; tr.l.rec.seen = (!body, s.abbrev, s.kind == "def"); tr.l.rec.field = matches!(s.body, Body::Record(_) | Body::Data { .. }); tr.l.rec.grow = if body { s.kind == "def" && (!s.abbrev || tr.l.rec.here) } else { tr.l.rec.here }; tr.l.rec.grown.clear() };
    tr.l.sites.busy.clear();
    tr.l.sites.root = if let Body::Term(t) = s.body { t } else { NONE };
    attempt(|| {
        let mut r = s.clone();
        part(tr, false);
        for b in &mut r.binders { b.ty = calls(tr, b.ty) }
        r.result = calls(tr, r.result);
        match &mut r.body {
            Body::Term(t) => { part(tr, true); crate::rec::at_fields(tr, s, *t); *t = calls(tr, *t) }
            Body::Record(fs) => for f in fs { f.2 = calls(tr, f.2) },
            Body::Data { ctors, .. } => for c in ctors { c.1 = calls(tr, c.1) },
            _ => {}
        }
        r
    }).unwrap_or_else(|_| s.clone())
}
