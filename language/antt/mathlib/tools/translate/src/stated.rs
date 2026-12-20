// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that lets state. antt would write out the type that it infers, with little shared, and compare it anew at each use.
//! So a shared term states the type at which it is most often used, and that type shares its parts with the rest.
use crate::kernel::T;
use crate::level::ItemId;
use crate::out::*;
use crate::sig::*;
use crate::term::*;
use crate::tr::*;
use crate::util::*;

/// The type of a translated term, by a term of Lean's: this type, this term's type, Coded of this type, the proposition in this shape, or this type's universe (which no let states).
#[derive(Clone, Copy, PartialEq)]
pub enum Has { Type(E), TypeOf(E), Code(E), Form(Sh, E), Universe(E), /** the rest of the type of a constant that is partly applied, which no let states */ Rest(E) }
/// For each term, the types at which it was checked, each with its trace and the number of such checks.
#[derive(Default)]
pub struct Types(Map<A, Vec<(Has, T, u32)>>, /** A type is being written. */ pub bool, /** the type that antt infers, with the term's whole trace */ Map<A, (Has, T)>);

/// A let is left out if its type has more nodes than this many times those that it saves.
const GAIN: f64 = 2.0;
/// The most steps that serves_all may take.
const SEARCH: u64 = 250_000;
/// A type with this many unshared nodes isn't stated.
const MOST: f64 = 100.0;

impl Tr {
    pub fn has(&mut self, a: A, h: Has, t: T, n: u32) {
        if self.open.is_none() || matches!(self.l.o.n(a), AN::Var(_) | AN::Global(..) | AN::Univ(_) | AN::Nat(_) | AN::Dim(_)) { return }
        let v = self.l.types.0.entry(a).or_default();
        match v.iter_mut().find(|x| x.0 == h) { Some(x) => x.2 += n, None => if v.len() < 8 { v.push((h, t, n)) } }
    }
    /// As has, for a type that follows from the term alone. t is the trace of the whole term.
    pub fn has_own(&mut self, a: A, h: Has, t: T) { self.has(a, h, t, 0); if self.open.is_some() { self.l.types.2.entry(a).or_insert((h, t)); } }
    /// The type of the closed term a, if it is small and neither needs a shut definition unfolded.
    pub fn own_type(&mut self, a: A) -> Option<A> {
        let (h, t) = *self.l.types.2.get(&a)?;
        let m = self.cx.mark();
        (self.l.types.1, self.l.in_proof) = (true, false);
        let u = attempt(|| self.written(h));
        self.l.types.1 = false;
        self.cx.push(t);
        let t = self.cx.take(m);
        u.ok().filter(|&u| self.l.o.tree_size(u) < 2000 && self.items_of(t).into_iter().all(|i| self.is_open(i)))
    }
    fn is_open(&self, i: ItemId) -> bool { crate::base::row(i, "main").map_or(self.open.unwrap().contains(&i), |r| r.open != "unfoldable") }
    /// Gives b the types of a, if it has none.
    pub fn has_as(&mut self, a: A, b: A) { if a != b { if let Some(v) = self.l.types.0.get(&a).cloned() { self.l.types.0.entry(b).or_insert(v); } } }
    fn written(&mut self, h: Has) -> A {
        match h {
            Has::Type(t) => self.ty(t),
            Has::TypeOf(e) => { let t = self.cx.infer(e); self.ty(t) }
            Has::Code(t) => { let (l, a) = (self.alev(t), self.ty(t)); self.l.o.call("Coded", &l, &[a]) }
            Has::Form(s, p) => self.form_ty(s, p),
            Has::Universe(t) => { let l = self.alev(t); self.l.o.univ(&l) }
            Has::Rest(_) => unreachable!(),
        }
    }
    /// The term r with each shared part marked: with the type to state, or to be written at each use. The traces are pushed.
    /// only: the shut definitions that may unfold, if not all may.
    pub fn state_types(&mut self, r: A, only: Option<&[ItemId]>) -> A { let mut rs = [r]; self.state_all(&mut rs, only); rs[0] }
    /// The same for terms that share their lets.
    pub fn state_all(&mut self, rs: &mut [A], only: Option<&[ItemId]>) {
        let mut out = Map::default();
        if self.open.is_none() { return }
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
        while let Some(a) = heap.pop() {
            let (m, had, _) = uses[&a];
            let mut written = m;
            if m >= 2.0 && a < old && self.l.types.0.contains_key(&a) {
                written = 1.0;
                if !out.contains_key(&a) && !matches!(self.l.o.n(a), AN::Ann(..)) {
                    let (u, size) = self.best_type(a, only, &shared, &out, &mut seen);
                    if (m - 1.0) * self.down_to(a, &shared, 1e4) * GAIN < size { out.insert(a, NONE); shared.remove(&a); written = m }
                    else if let Some((u, t)) = u { self.cx.push(t); out.insert(a, u); want(&mut uses, &mut heap, u, 1.0) }
                } else if out.get(&a) == Some(&NONE) { written = m }
            }
            uses.insert(a, (uses[&a].0, written.max(had), false));
            if written > had { self.l.o.parts(self.l.o.n(a), |x| want(&mut uses, &mut heap, x, written - had)); }
        }
        /// a with its parts marked, without and with its own mark.
        fn go(o: &mut Out, a: A, types: &Map<A, A>, done: &mut Map<A, (A, A)>) -> (A, A) {
            if let Some(&r) = done.get(&a) { return r }
            deep();
            let n = match o.n(a) {
                AN::App(f, x) => AN::App(head(o, f, types, done), go(o, x, types, done).1),
                AN::Named(f, m, l, x) => AN::Named(if let AN::App(..) | AN::Named(..) = o.n(f) { go(o, f, types, done).0 } else { go(o, f, types, done).1 }, m, l, go(o, x, types, done).1),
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
        let mut done = Map::default();
        if !out.is_empty() { for r in rs { *r = go(&mut self.l.o, *r, &out, &mut done).1 } }
    }
    /// The type that a let of a states, with its trace, and the size of the type that the kernel gets.
    fn best_type(&mut self, a: A, only: Option<&[ItemId]>, shared: &Set<A>, out: &Map<A, A>, seen: &mut (Vec<u32>, u32)) -> (Option<(A, T)>, f64) {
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
            let (m, was) = (self.cx.mark(), self.l.in_proof);
            self.l.types.1 = true;
            let u = attempt(|| self.written(h));
            self.l.types.1 = false;
            if let Ok(u) = u {
                let size = self.down_to(u, shared, MOST);
                if size < MOST && !self.may_reach(u, a, out, seen) && !self.names_replaced(u, a, checked) && (!checked || self.serves_all(h, &hs)) {
                    self.cx.push(t);
                    let t = self.cx.take(m);
                    if only.is_none_or(|only| self.items_of(t).into_iter().all(|i| only.contains(&i) || self.is_open(i))) { return (Some((u, t)), size) }
                }
                least = least.min(size);
            }
            self.cx.drop_to(m);
            self.l.in_proof = was;
        }
        (None, if least < 1e9 { least } else { 0.0 })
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
    /// The size of u as a tree down to shared parts, or `most` if that is less.
    fn down_to(&self, u: A, shared: &Set<A>, most: f64) -> f64 {
        let (o, mut todo, mut n) = (&self.l.o, vec![], 1.0);
        o.parts(o.n(u), |y| todo.push(y));
        while let Some(x) = todo.pop() {
            if n >= most { break }
            if shared.contains(&x) || matches!(o.n(x), AN::Var(_)) { continue }
            n += 1.0;
            o.parts(o.n(x), |y| todo.push(y));
        }
        if shared.contains(&u) && matches!(self.l.types.0[&u][0].0, Has::Universe(_)) { 1.0 } else { n }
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
