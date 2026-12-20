// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that the lets of an exact text state. antt would write out the type that it infers, with little shared, and compare it anew at each use.
//! So a shared term states the type at which it is most often used, and that type shares its parts with the text.
use crate::kernel::T;
use crate::level::ItemId;
use crate::out::*;
use crate::sig::*;
use crate::term::*;
use crate::tr::*;
use crate::util::*;
use std::rc::Rc;
use std::sync::Arc;

/// The type of a translated term, by a term of Lean's: this type, this term's type, Coded of this type, the proposition in this shape, or this type's universe (which no let states).
#[derive(Clone, Copy, PartialEq)]
pub enum Has { Type(E), TypeOf(E), Code(E), Form(Sh, E), Universe(E), /** the rest of the type of a constant that is partly applied, which no let states */ Rest(E), /** the same, which a let states: an index into Types::calls */ After(u32) }
/// For each term, the types at which it was checked, each with its trace and the number of such checks.
#[derive(Default)]
pub struct Types(Map<A, Vec<(Has, T, u32)>>, /** the parts of items that types have named */ Map<String, (ItemId, &'static str)>,
    /** a constant's signature, what is left of its type, and its first arguments */ Vec<(Arc<Sig>, E, Vec<E>)>,
    /** the type that follows from the term alone, with the term's whole trace */ Map<A, (Has, T)>, /** the free variables */ Map<A, Rc<[V]>>,
    /** the item's lemmas, and those of them that don't stand before the slot in hand */ pub Set<String>, Set<String>);
/// The items that have a text. A stated type names no other.
pub static KNOWN: std::sync::RwLock<Option<Set<ItemId>>> = std::sync::RwLock::new(None);
/// In a text that is exact throughout (TR_EXACT).
pub fn on() -> bool { static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| !crate::table::held() && std::env::var_os("TR_EXACT").is_some()); *ON }
/// The names that may unfold where the text stands, and the levels in scope.
struct Scope<'a> { line: Vec<String>, levels: &'a [String], vars: &'a [V], body: bool }

/// A let is left out if its type has more nodes than this many times those that it saves.
const GAIN: f64 = 2.0;
/// The most steps that serves_all may take.
const SEARCH: u64 = 250_000;
/// A type with this many unshared nodes isn't stated.
const MOST: f64 = 3000.0;
/// How often the printer is asked for the lets that have no type yet.
const ROUNDS: u32 = 3;

impl Tr {
    pub fn has(&mut self, a: A, h: Has, t: T, n: u32) {
        if !on() || self.open.is_none() || self.l.dec.on || self.l.rec.on || matches!(self.l.o.n(a), AN::Var(_) | AN::Global(..) | AN::Univ(_) | AN::Nat(_) | AN::Dim(_) | AN::Hole) { return }
        let v = self.l.types.0.entry(a).or_default();
        match v.iter_mut().find(|x| x.0 == h) { Some(x) => x.2 += n, None => if v.len() < 8 { v.push((h, t, n)) } }
    }
    /// f is the main part of a constant of the type t at xs. Notes the type of the call at its arguments up to the last named one.
    pub fn has_rest(&mut self, mut f: A, mut t: E, sig: &Arc<Sig>, xs: &[E]) {
        let n = xs.len().min(sig.params.len());
        let Some(k) = (0..sig.params.len()).rposition(|i| sig.params[i].mode != Mode::Explicit || sig.takes[i]).map(|k| k + 1) else { return };
        if k >= n || sig.params.iter().any(|p| p.plain) || sig.params[k..].iter().any(|p| matches!(p.kind, PK::Type { .. })) { return }
        for _ in k..n { let AN::App(g, _) = self.l.o.n(f) else { return }; f = g }
        let Some([x]) = self.l.types.0.get_mut(&f).map(|v| &mut v[..]) else { return };
        let Has::Rest(_) = x.0 else { return };
        x.0 = Has::After(self.l.types.2.len() as u32);
        for _ in 0..k { let N::Pi(_, b) = self.cx.n(t) else { unreachable!() }; t = b }
        self.l.types.2.push((sig.clone(), t, xs[..k].to_vec()));
    }
    /// Before the slots of an item are marked, in their order.
    pub fn begin_types(&mut self) { self.l.types.6 = self.l.types.5.clone() }
    /// The slot with its shared parts marked.
    pub fn with_types(&mut self, s: &Slot) -> Slot {
        let (mut s, proof) = (s.clone(), matches!(s.kind, "thm" | "aux"));
        if !on() || self.open.is_none() || s.mutual != 0 || !matches!(s.body, Body::Term(_) | Body::Hole) { return s }
        let was = (self.l.in_proof, self.l.sites.frozen, self.cx.mark(), self.cx.k.steps);
        (self.l.sites.frozen, self.cx.k.steps) = (true, 0);
        let (levels, vars) = (s.levels.clone(), s.binders.iter().map(|b| b.var).collect::<Vec<V>>());
        if let (Body::Term(b), true) = (&s.body, proof && crate::table::on() && s.unfolding.is_empty() && !matches!(self.l.o.n(s.result), AN::Unfold(..))) {
            self.l.in_proof = true;
            let mut rs: Vec<A> = s.binders.iter().map(|b| b.ty).chain([s.result, *b]).collect();
            self.state_all(&mut rs, &Scope { line: vec![], levels: &levels, vars: &[], body: true }, Some(&s));
            (s.body, s.result) = (Body::Term(rs.pop().unwrap()), rs.pop().unwrap());
            for (x, t) in s.binders.iter_mut().zip(rs) { x.ty = t }
        } else {
            self.l.in_proof = s.kind == "aux";
            for b in &mut s.binders { b.ty = self.state_types(b.ty, &Scope { line: vec![], levels: &levels, vars: &vars, body: false }) }
            let line = match self.l.o.n(s.result) { AN::Unfold(k, _) if k < INLINE => self.l.split.unfolds[k as usize].clone(), _ => vec![] };
            s.result = self.state_types(s.result, &Scope { line, levels: &levels, vars: &vars, body: false });
            if let Body::Term(b) = &mut s.body {
                self.l.in_proof = proof;
                *b = self.state_types(*b, &Scope { line: s.unfolding.clone(), levels: &levels, vars: &vars, body: true });
            }
        }
        (self.l.in_proof, self.l.sites.frozen, self.cx.k.steps) = (was.0, was.1, was.3);
        self.cx.drop_to(was.2);
        self.l.types.6.remove(&s.name);
        s
    }
    /// Notes the parts of items that the stated types have brought into a text with these names.
    pub fn types_use<'a>(&mut self, names: impl Iterator<Item = &'a String>) { self.l.used.extend(names.filter_map(|n| self.l.types.1.get(n))) }
    /// As has, for a type that follows from the term alone. t is the trace of the whole term.
    pub fn has_own(&mut self, a: A, h: Has, t: T) { self.has(a, h, t, 0); if self.l.types.0.contains_key(&a) { self.l.types.3.entry(a).or_insert((h, t)); } }
    /// The type of the closed term a, if it is small and closed, and neither needs a shut definition unfolded.
    pub fn own_type(&mut self, a: A) -> Option<A> {
        let (h, t) = *self.l.types.3.get(&a)?;
        let (m, mode) = (self.cx.mark(), self.cx.k.mode);
        (self.l.sites.frozen, self.l.in_proof, self.cx.k.steps) = (true, false, 0);
        let u = attempt(|| self.written(h));
        (self.l.sites.frozen, self.cx.k.mode) = (false, mode);
        self.cx.push(t);
        let t = self.cx.take(m);
        let items = self.items_of(t);
        u.ok().filter(|&u| self.l.o.tree(u) < 2000 && !self.constructed(a) && self.free(u).is_empty() && self.line(&items).is_empty())
    }
    pub fn free(&mut self, a: A) -> Rc<[V]> {
        if let Some(r) = self.l.types.4.get(&a) { return r.clone() }
        let (n, mut kids) = (self.l.o.n(a), vec![]);
        let v = self.l.o.parts(n, |x| if x != NONE { kids.push(x) });
        let sets: Vec<Rc<[V]>> = kids.iter().map(|&x| self.free(x)).collect();
        let under = |k: usize| match n { AN::Lam(..) => true, AN::Pi(..) | AN::Sigma(..) | AN::TLam(..) => k == 1, AN::Let(..) => k + 1 == kids.len(), AN::Coe(..) => k == 2, _ => false };
        let mut r: Vec<V> = sets.iter().enumerate().flat_map(|(k, s)| s.iter().copied().filter(move |&x| !under(k) || Some(x) != v)).collect();
        if let AN::Var(v) | AN::Inst(v, _) = n { r.push(v) }
        r.sort(); r.dedup();
        let r = sets.into_iter().find(|s| **s == r[..]).unwrap_or_else(|| r.into());
        self.l.types.4.insert(a, r.clone());
        r
    }
    /// Are the variables of u bound where a let of a stands? outer: those that are bound around all lets.
    fn within(&mut self, u: A, a: A, outer: &[V]) -> bool {
        let (x, y) = (self.free(u), self.free(a));
        let depth = |v: &V| self.l.o.vars[*v as usize].depth;
        let top = y.iter().map(depth).max().unwrap_or(0);
        x.iter().all(|v| y.contains(v) || outer.contains(v) || depth(v) < top)
    }
    /// a proves p in the shape s, if nothing else is known of it.
    pub fn has_else(&mut self, a: A, s: Sh, p: E) { if !self.l.types.0.contains_key(&a) { self.has(a, Has::Form(s, p), 0, 0) } }
    /// Gives b the types of a, if it has none.
    pub fn has_as(&mut self, a: A, b: A) { if a != b { if let Some(v) = self.l.types.0.get(&a).cloned() { self.l.types.0.entry(b).or_insert(v); } } }
    fn written(&mut self, h: Has) -> A {
        match h {
            Has::Type(t) => self.ty(t),
            Has::TypeOf(e) => { let t = self.cx.infer(e); self.ty(t) }
            Has::Code(t) => { let (l, a) = (self.alev(t), self.ty(t)); self.l.o.call("Coded", &l, &[a]) }
            Has::Form(s, p) => { if !self.has_shape(s, p) { crate::fail!("internal", "no such form") } self.form_ty(s, p) }
            Has::After(k) => {
                let (sig, mut t, mut xs) = self.l.types.2[k as usize].clone();
                let from = xs.len();
                for p in &sig.params[from..] {
                    let N::Pi(d, b) = self.cx.n(t) else { unreachable!() };
                    let d = self.cx.inst(d, &xs);
                    let x = self.fresh(t, d, if let PK::Proof(s) = p.kind { proof_tag(s) } else { DATA }, &xs);
                    xs.push(x);
                    t = b;
                }
                let r = self.cx.inst(t, &xs);
                let r = if let Res::Proof(s) = sig.res { self.form_ty(s, r) } else { self.ty(r) };
                xs[from..].iter().rev().fold(r, |r, &x| { let (v, a) = (self.v(x, false), self.local_ty(x, false)); self.l.o.mk(AN::Pi(Mode::Explicit, v, a, r)) })
            }
            Has::Universe(t) => { let l = self.alev(t); self.l.o.univ(&l) }
            Has::Rest(_) => unreachable!(),
        }
    }
    /// The term r with each shared part marked: with the type to state, or to be written at each use.
    fn state_types(&mut self, r: A, scope: &Scope) -> A { let mut rs = [r]; self.state_all(&mut rs, scope, None); rs[0] }
    /// The same for the binders' types, the result and the proof of a slot, which share their lets.
    fn state_all(&mut self, rs: &mut [A], scope: &Scope, slot: Option<&Slot>) {
        let mut out = Map::default();
        let old = self.l.o.nodes.len() as A;
        // The parts that occur more than once. A term that no let can bind is written each time, so its parts count each time too.
        let (mut count, mut todo): (Map<A, u8>, _) = (Map::default(), rs.to_vec());
        while let Some(a) = todo.pop() {
            let n = count.entry(a).or_default();
            if *n == 2 { continue }
            *n += 1;
            if *n == 1 || !self.l.types.0.contains_key(&a) { self.l.o.parts(self.l.o.n(a), |x| todo.push(x)); }
        }
        let mut shared: Set<A> = count.into_iter().filter(|&(a, n)| n == 2 && self.l.types.0.contains_key(&a)).map(|x| x.0).collect();
        // Parents come before their parts. For each term: how often it is wanted, how often written, and whether it is in the heap.
        let (mut uses, mut heap, mut seen): (Map<A, (f64, f64, bool)>, std::collections::BinaryHeap<A>, (Vec<u32>, u32)) = Default::default();
        fn want(uses: &mut Map<A, (f64, f64, bool)>, heap: &mut std::collections::BinaryHeap<A>, x: A, n: f64) {
            let u = uses.entry(x).or_default();
            u.0 += n;
            if !u.2 && u.1 < 2.0 { u.2 = true; heap.push(x) }
        }
        for &r in rs.iter() { want(&mut uses, &mut heap, r, 1.0) }
        let mut tried = Set::default();
        for round in 0.. {
            while let Some(a) = heap.pop() {
                let (m, had, _) = uses[&a];
                let mut written = m;
                if m >= 2.0 && (a < old || self.l.o.nodes.len() < 4 * old as usize + 100_000) && self.l.types.0.contains_key(&a) {
                    written = 1.0;
                    if !out.contains_key(&a) && !matches!(self.l.o.n(a), AN::Ann(..)) {
                        tried.insert(a);
                        let (u, size) = self.best_type(a, scope, &shared, &out, &mut seen);
                        if (m - 1.0) * self.down_to(a, &shared, 1e4) * GAIN < size { out.insert(a, NONE); shared.remove(&a); written = m }
                        else if let Some(u) = u { out.insert(a, u); want(&mut uses, &mut heap, u, 1.0) }
                        else if !self.l.o.inferable(a) { written = m }
                    } else if out.get(&a) == Some(&NONE) { written = m }
                }
                uses.insert(a, (uses[&a].0, written.max(had), false));
                if written > had { self.l.o.parts(self.l.o.n(a), |x| want(&mut uses, &mut heap, x, written - had)); }
            }
            // The printer binds more than was counted, where a term stands under several binders of one variable.
            let mut done = Map::default();
            let marked: Vec<A> = rs.iter().map(|&r| { let m = go(&mut self.l.o, r, &out, &mut done); if slot.is_some() { m.1 } else { m.0 } }).collect();
            if round == ROUNDS || rs.iter().all(|&r| self.l.o.tree(r) < 300) { return rs.copy_from_slice(&marked) }
            let unfolds = |k: u32| self.l.split.unfolds[k as usize].clone();
            let opts = crate::print::Opts::new(&unfolds);
            let bare = attempt(|| match slot {
                None => crate::print::untyped(&self.l.o, marked[0], &opts, scope.vars, scope.body),
                Some(s) => {
                    let (mut s, n) = (s.clone(), marked.len() - 2);
                    for (x, &t) in s.binders.iter_mut().zip(&marked) { x.ty = t }
                    (s.result, s.body) = (marked[n], Body::Term(marked[n + 1]));
                    crate::print::untyped_both(&self.l.o, &s, marked[n + 1], &opts)
                }
            });
            let Ok(bare) = bare else { return rs.copy_from_slice(&marked) };
            let back: Map<A, A> = done.iter().map(|(&a, b)| (b.0, a)).collect();
            for a in bare.into_iter().map(|b| back.get(&b).copied().unwrap_or(b)) {
                if self.l.types.0.contains_key(&a) && tried.insert(a) { let u = uses.entry(a).or_default(); u.0 = u.0.max(3.0); if !u.2 { u.2 = true; heap.push(a) } }
            }
            if heap.is_empty() { return rs.copy_from_slice(&marked) }
        }
        /// a with its parts marked, without and with its own mark.
        fn go(o: &mut Out, a: A, types: &Map<A, A>, done: &mut Map<A, (A, A)>) -> (A, A) {
            if let Some(&r) = done.get(&a) { return r }
            deep();
            let n = match o.n(a) {
                AN::App(f, x) => AN::App(head(o, f, types, done), go(o, x, types, done).1),
                AN::Named(f, m, l, x) => AN::Named(if let AN::App(..) | AN::Named(..) = o.n(f) { go(o, f, types, done).0 } else { go(o, f, types, done).1 }, m, l, go(o, x, types, done).1),
                n @ (AN::Raw(..) | AN::Elim(..) | AN::Case(..) | AN::Site(..) | AN::Mark(..) | AN::Inst(..) | AN::Unfold(..)) => o.map(n, &mut |o, x| go(o, x, types, done).0),
                n => o.map(n, &mut |o, x| go(o, x, types, done).1),
            };
            let b = o.mk(n);
            let c = match types.get(&a) {
                None => b,
                Some(&NONE) => o.mk(AN::Unfold(INLINE, b)),
                Some(&t) => { let (t, e) = (go(o, t, types, done).1, o.mk(AN::Unfold(STATED, b))); o.mk(AN::Ann(t, e)) }
            };
            done.insert(a, (b, c));
            (b, c)
        }
        fn head(o: &mut Out, f: A, types: &Map<A, A>, done: &mut Map<A, (A, A)>) -> A { let r = go(o, f, types, done); if matches!(o.n(f), AN::App(..)) { r.0 } else { r.1 } }
    }
    /// The type that a let of a states, and the size of the type that the kernel gets.
    fn best_type(&mut self, a: A, scope: &Scope, shared: &Set<A>, out: &Map<A, A>, seen: &mut (Vec<u32>, u32)) -> (Option<A>, f64) {
        let mut hs = self.l.types.0[&a].clone();
        hs.sort_by_key(|h| std::cmp::Reverse(h.2));
        let (checked, mut least) = (!self.l.o.inferable(a) || self.constructed(a), 1e9f64);
        if checked && hs.len() == 8 { return (None, 0.0) }
        for &(h, t, _) in &hs {
            if let Has::Rest(t) = h {
                let (mut todo, mut seen) = (vec![t], Set::default());
                while let Some(e) = todo.pop() { if seen.insert(e) { self.cx.n(e).map(|x, _| { todo.push(x); x }); } }
                return (None, seen.len() as f64 * 1.3);
            }
            if let Has::Universe(_) = h { return (None, 0.0) }
            let (m, was, used) = (self.cx.mark(), (self.l.in_proof, self.cx.k.mode), std::mem::take(&mut self.l.used));
            let (u, mut found) = (attempt(|| self.written(h)), None);
            for x in std::mem::take(&mut self.l.used) { if !used.contains(&x) { self.l.types.1.insert(crate::base::item_name(x.0, x.1), x); } }
            if let Ok(u) = u {
                let size = self.down_to(u, shared, 10.0 * MOST);
                if size < MOST && self.may_name(u, shared, scope.levels) && self.within(u, a, scope.vars) && !self.may_reach(u, a, out, seen) && !self.names_replaced(u, a, checked) && (!checked || self.serves_all(h, &hs)) {
                    self.cx.push(t);
                    let t = self.cx.take(m);
                    let items = self.items_of(t);
                    if self.line(&items).iter().all(|x| scope.line.contains(x)) { found = Some((u, size)) }
                }
                least = least.min(size);
            }
            self.cx.drop_to(m);
            (self.l.in_proof, self.cx.k.mode, self.l.used) = (was.0, was.1, used);
            if let Some((u, size)) = found { return (Some(u), size) }
        }
        // What antt writes is larger than the stated type, and much larger where it may unfold.
        (None, if least < 1e9 { least * 5.0 } else { 0.0 })
    }
    fn constructed(&self, mut a: A) -> bool {
        let o = &self.l.o;
        while let AN::App(f, _) | AN::Named(f, ..) = o.n(a) { a = f }
        matches!(o.n(a), AN::Global(g, l) if o.text(l).is_empty() && crate::names::is_ctor(o.text(g)))
    }
    /// u names a variable that a doesn't, and for which a term was put in. Where a stands, that name may mean another variable.
    /// If antt can infer the type of a, this matters only where the variable is free in u.
    fn names_replaced(&self, u: A, a: A, checked: bool) -> bool {
        let o = &self.l.o;
        let own = o.variables(&[a]);
        o.variables(&[u]).into_iter().any(|v| !own.contains(&v) && o.replaced.contains(&v) && (checked || o.is_free(v, u)))
    }
    /// antt can't infer the type of the term. Does h describe its type at each use, as a short search shows? The traces are pushed.
    fn serves_all(&mut self, h: Has, hs: &[(Has, T, u32)]) -> bool {
        let k = &mut self.cx.k;
        let (before, end) = ((k.limit, k.mode, k.eager), k.steps + SEARCH);
        if k.limit == 0 || k.limit > end { k.limit = end }
        let typed = |tr: &mut Tr, x: Has| if let Has::TypeOf(e) = x { Has::Type(tr.cx.infer(e)) } else { x };
        let all = attempt(|| hs.iter().all(|&(g, ..)| g == h || match (typed(self, h), typed(self, g)) {
            (Has::Type(a), Has::Type(b)) | (Has::Code(a), Has::Code(b)) => self.soft(a, b),
            (Has::Form(s, p), Has::Form(r, q)) => s == r && self.same_form(s, p, q),
            _ => false,
        }));
        (self.cx.k.limit, self.cx.k.mode, self.cx.k.eager) = before;
        all.unwrap_or(false)
    }
    /// The number of u's nodes down to shared parts, or `most` if that is less.
    fn down_to(&self, u: A, shared: &Set<A>, most: f64) -> f64 {
        let (o, mut todo, mut n, mut seen) = (&self.l.o, vec![], 1.0, Set::default());
        o.parts(o.n(u), |y| todo.push(y));
        while let Some(x) = todo.pop() {
            if n >= most { break }
            if shared.contains(&x) || matches!(o.n(x), AN::Var(_)) || o.tree(x) > 8 && !seen.insert(x) { continue }
            n += 1.0;
            o.parts(o.n(x), |y| todo.push(y));
        }
        if shared.contains(&u) && matches!(self.l.types.0[&u][0].0, Has::Universe(_)) { 1.0 } else { n }
    }
    /// Are u's levels in scope, and its names declared?
    fn may_name(&self, u: A, shared: &Set<A>, levels: &[String]) -> bool {
        let (o, mut todo, mut seen, known) = (&self.l.o, vec![u], Set::default(), KNOWN.read().unwrap());
        while let Some(x) = todo.pop() {
            if shared.contains(&x) || !seen.insert(x) { continue }
            if let AN::Global(_, l) | AN::Univ(l) = o.n(x) { if o.text(l).split([' ', ',', '(', ')']).any(|w| w.starts_with('ℓ') && !levels.iter().any(|l| l == w)) { return false } }
            if matches!(o.n(x), AN::Global(g, _) if self.l.types.6.contains(o.text(g))) { return false }
            if let (AN::Global(g, _), Some(known)) = (o.n(x), &*known) { if self.l.types.1.get(o.text(g)).is_some_and(|i| !known.contains(&i.0) && !crate::base::is_base(i.0)) { return false } }
            o.parts(o.n(x), |y| todo.push(y));
        }
        true
    }
    /// Do the parts of u, and their stated types, lead to a? True also if the walk is long.
    fn may_reach(&self, u: A, a: A, stated: &Map<A, A>, (seen, walk): &mut (Vec<u32>, u32)) -> bool {
        let o = &self.l.o;
        seen.resize(o.nodes.len(), 0);
        *walk += 1;
        let (mut todo, mut steps) = (vec![u], 0);
        while let Some(x) = todo.pop() {
            if x == a || steps > 20_000 { return true }
            if std::mem::replace(&mut seen[x as usize], *walk) == *walk { continue }
            steps += 1;
            o.parts(o.n(x), |y| todo.push(y));
            todo.extend(stated.get(&x).filter(|&&t| t != NONE));
        }
        false
    }
}
