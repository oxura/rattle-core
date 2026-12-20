// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! For a client's exact text, after all is translated: drops the codes that a declaration takes and doesn't use, from its signature and
//! from all its uses, puts an auxiliary proof in the place of its one call, and spells the connectives as the library does.
use crate::out::*;
use crate::util::*;

/// The slots of one item, with their terms.
pub struct Unit { pub o: Out, pub slots: Vec<Slot>, pub unfolds: Vec<Vec<String>>, /** the kernel's steps for the item */ pub steps: u64 }
/// For a name: which of its arguments are dropped.
pub type Dropped = Map<String, Drop>;
/// By place, and the names of those that are not explicit.
#[derive(Clone, PartialEq)]
pub struct Drop { pub at: Vec<bool>, named: Vec<String> }
impl Drop { fn has(&self, o: &Out, n: AN, k: u32) -> bool { match n { AN::Named(_, _, l, _) => self.named.iter().any(|x| x == o.text(l)), _ => self.named.is_empty() && self.at.get(k as usize).is_some_and(|&x| x) } } }

/// The terms of a slot: those of its signature, and those of its body.
fn terms(s: &mut Slot) -> Vec<&mut A> {
    let mut r: Vec<&mut A> = s.binders.iter_mut().map(|b| &mut b.ty).collect();
    r.push(&mut s.result);
    match &mut s.body { Body::Term(b) => r.push(b), Body::Record(f) => r.extend(f.iter_mut().map(|x| &mut x.2)), Body::Data { ctors, .. } => r.extend(ctors.iter_mut().map(|x| &mut x.1)), Body::Hole => {} }
    r
}
/// For each node: the global at its head, as a symbol, and its number of arguments.
fn heads(o: &Out) -> Vec<(u32, u32)> {
    let mut r: Vec<(u32, u32)> = Vec::with_capacity(o.nodes.len());
    for &n in &o.nodes { r.push(match n { AN::App(f, _) | AN::Named(f, ..) => { let h = r[f as usize]; (h.0, h.1 + 1) } AN::Global(g, _) => (g, 0),
        AN::Unfold(STATED | INLINE, e) => r[e as usize], AN::Ann(_, e) if matches!(o.n(e), AN::Unfold(STATED, _)) => r[e as usize], _ => (NONE, 0) }) }
    r
}
/// The variables of a lemma that has its binders in its type, each with its type, and what follows them in the type and the body.
fn inner(o: &Out, s: &Slot) -> (Vec<(V, A)>, A, A) {
    let Body::Term(mut b) = s.body else { unreachable!() };
    let (mut t, mut r) = (s.result, vec![]);
    if let AN::Unfold(..INLINE, u) = o.n(t) { t = u }
    while let (AN::Pi(_, v, a, u), AN::Lam(w, c)) = (o.n(t), o.n(b)) { if v != w { break } r.push((v, a)); (t, b) = (u, c) }
    (r, t, b)
}
fn is_inner(s: &Slot) -> bool { s.kind == "aux" && s.binders.is_empty() && matches!(s.body, Body::Term(_)) }
/// Marks the applications whose argument is dropped.
pub fn gone(o: &Out, dropped: &Dropped) -> Vec<bool> {
    let h = heads(o);
    let mut seen: Map<u32, Option<&Drop>> = Map::default();
    o.nodes.iter().map(|&n| match n {
        AN::App(f, _) | AN::Named(f, ..) if h[f as usize].0 != NONE => { let (g, k) = h[f as usize]; seen.entry(g).or_insert_with(|| dropped.get(o.text(g))).is_some_and(|d| d.has(o, n, k)) }
        _ => false,
    }).collect()
}
impl Unit {
    /// Keeps only the terms that the slots reach, without the dropped binders and arguments.
    pub fn rebuild(&mut self, dropped: &Dropped) {
        let o = &mut self.o;
        for s in &mut self.slots {
            let Some(d) = dropped.get(&s.name).map(|d| &d.at) else { continue };
            if is_inner(s) {
                let (vs, mut t, mut b) = inner(o, s);
                for (k, &(v, a)) in vs.iter().enumerate().rev() { if !d.get(k).is_some_and(|&x| x) { t = o.push(AN::Pi(Mode::Explicit, v, a, t)); b = o.push(AN::Lam(v, b)) } }
                if let AN::Unfold(k @ ..INLINE, _) = o.n(s.result) { t = o.push(AN::Unfold(k, t)) }
                (s.result, s.body) = (t, Body::Term(b));
                continue;
            }
            if let Body::Data { params, .. } = &mut s.body { *params -= d.iter().filter(|&&x| x).count() }
            let mut k = 0;
            s.binders.retain(|_| { k += 1; !d[k - 1] });
        }
        let gone = gone(o, dropped);
        let mut roots: Vec<&mut A> = self.slots.iter_mut().flat_map(terms).collect();
        o.keep(&mut roots, &gone);
    }
    /// Each call in the live slots, once: the name, the number of arguments if the body may replace the call (else NONE), the levels and the calling slot.
    /// proves tells whether a name is that of a theorem.
    pub fn calls(&self, live: &dyn Fn(usize) -> bool, id: &dyn Fn(&str) -> Option<u32>, proves: &dyn Fn(&str) -> bool) -> Vec<(u32, u32, String, usize)> {
        const INFER: [&str; 11] = ["all-at", "eq-out", "and-fst", "and-snd", "iff-fst", "iff-snd", "not-at", "ex-con", "ex-out-con", "or-con", "or-out-con"];
        let (o, mut r) = (&self.o, vec![]);
        for (k, s) in self.slots.iter().enumerate() {
            if !live(k) { continue }
            // The place of a term. 0: in a type, or in data within a proof; 1: antt infers its type; 2: antt checks it against a type.
            let all: Vec<A> = terms(&mut s.clone()).into_iter().map(|x| *x).collect();
            let (open, proof) = (matches!(s.kind, "def" | "thm") && matches!(s.body, Body::Term(_)), s.kind == "thm");
            let mut todo: Vec<(A, u8)> = all.iter().enumerate().map(|(i, &a)| (a, if open && i + 1 == all.len() { 2 } else { 0 })).collect();
            let (mut seen, mut found): (Set<(A, u8)>, Map<A, (u32, u32, String, usize)>) = Default::default();
            while let Some((a, m)) = todo.pop() {
                if !seen.insert((a, m)) { continue }
                let at = |x: u8| if m == 0 { 0 } else { x };
                match o.n(a) {
                    AN::App(..) | AN::Named(..) | AN::Global(..) => {
                        let (mut h, mut xs) = (a, vec![]);
                        while let AN::App(f, x) | AN::Named(f, _, _, x) = o.n(h) { xs.push(x); h = f }
                        let AN::Global(g, l) = o.n(h) else { todo.push((h, at(1))); todo.extend(xs.iter().map(|&x| (x, if proof && m < 2 { 0 } else { at(2) }))); continue };
                        todo.extend(xs.iter().map(|&x| (x, if proof && !proves(o.text(g)) { 0 } else { at(if INFER.contains(&o.text(g)) { 1 } else { 2 }) })));
                        let Some(t) = id(o.text(g)) else { continue };
                        let vars: Set<A> = xs.iter().copied().filter(|&x| matches!(o.n(x), AN::Var(_))).collect();
                        let e = found.entry(a).or_insert((t, xs.len() as u32, o.text(l).into(), k));
                        if m < 2 || vars.len() < xs.len() { e.1 = NONE }
                    }
                    AN::Unfold(STATED | INLINE, e) => todo.push((e, m)),
                    AN::Ann(t, e) if matches!(o.n(e), AN::Unfold(STATED, _)) => todo.extend([(t, 0), (e, m)]),
                    AN::Unfold(u, b) if u < INLINE => { r.extend(self.unfolds[u as usize].iter().filter_map(|x| id(x)).map(|t| (t, NONE, String::new(), k))); todo.push((b, at(2))) }
                    AN::Lam(_, b) | AN::Unfold(_, b) | AN::Case(_, _, b) => todo.push((b, at(2))),
                    AN::Let(_, t, e, b) => todo.extend([(t, 0), (e, at(if matches!(o.n(t), AN::Global(g, _) if o.text(g) == "_") { 1 } else { 2 })), (b, m)]),
                    AN::Ann(t, e) => todo.extend([(t, 0), (e, at(2))]),
                    AN::Record(_, xs) | AN::Tuple(xs) => todo.extend(o.lists[xs as usize].iter().map(|&x| (x, at(2)))),
                    AN::Coe(_, l) => todo.extend([(o.lists[l as usize][2], 0), (o.lists[l as usize][3], at(2))]),
                    AN::Elim(x, ms, cs) => { todo.push((x, at(1))); todo.extend(o.lists[ms as usize].iter().map(|&x| (x, 0))); todo.extend(o.lists[cs as usize].iter().map(|&x| (x, at(2)))) }
                    AN::Pi(..) | AN::Sigma(..) | AN::Raw(..) => { o.parts(o.n(a), |x| todo.push((x, 0))); }
                    n => { o.parts(n, |x| todo.push((x, at(1)))); }
                }
            }
            r.extend(found.into_values());
            r.extend(s.unfolding.iter().filter_map(|x| id(x)).map(|t| (t, NONE, String::new(), k)));
        }
        r
    }
    pub fn size(&self, k: usize) -> usize { if let Body::Term(b) = self.slots[k].body { self.o.dag_size(&[b]) } else { 0 } }
    /// The size of the slot's body, if it is a lemma that may stand in place of its call.
    pub fn movable(&self, k: usize) -> Option<usize> {
        let s = &self.slots[k];
        let (Body::Term(b), true) = (&s.body, s.kind == "thm" && s.unfolding.is_empty() && self.plain(s)) else { return None };
        Some(self.o.dag_size(&[*b]))
    }
    /// The slots with the bodies that `moved` gives in place of their calls.
    pub fn with_bodies<'a>(&'a self, moved: &dyn Fn(&str) -> Option<(&'a Unit, usize)>) -> Unit {
        struct From<'a> { o: &'a Out, vars: Map<V, V>, levels: Map<&'a str, String>, done: Map<A, A> }
        /// The text of levels, with other names for the parameters.
        fn levels(f: &From, l: &str) -> String {
            l.split_inclusive([' ', ',', '(', ')']).map(|w| { let x = w.trim_end_matches([' ', ',', '(', ')']); [f.levels.get(x).map_or(x, |y| y), &w[x.len()..]].concat() }).collect()
        }
        fn var(f: &mut From, to: &mut Out, v: V) -> V { if v == 0 { return to.blank() } *f.vars.entry(v).or_insert_with(|| {
            let w = to.new_var(f.o.text(f.o.vars[v as usize].hint), f.o.vars[v as usize].depth);
            if f.o.vars[v as usize].ty != NONE { to.vars[w as usize].ty = to.global("𝕀", "") }
            w
        }) }
        fn go<'a>(f: &mut From<'a>, to: &mut Out, a: A, moved: &dyn Fn(&str) -> Option<(&'a Unit, usize)>) -> A {
            if let Some(&r) = f.done.get(&a) { return r }
            let o = f.o;
            let (mut h, mut xs) = (a, vec![]);
            while let AN::App(g, x) | AN::Named(g, _, _, x) = o.n(h) { xs.push(x); h = g }
            if let Some((u, k)) = if let AN::Global(g, _) = o.n(h) { moved(o.text(g)) } else { None } {
                let (s, AN::Global(_, l)) = (&u.slots[k], o.n(h)) else { unreachable!() };
                let levels = s.levels.iter().map(|x| &**x).zip(levels(f, o.text(l)).split(", ").map(String::from)).collect();
                let vars = s.binders.iter().zip(xs.iter().rev()).map(|(b, &x)| { let AN::Var(v) = o.n(x) else { unreachable!() }; (b.var, var(f, to, v)) }).collect();
                let (mut g, Body::Term(b)) = (From { o: &u.o, vars, levels, done: Map::default() }, &s.body) else { unreachable!() };
                let (t, mut b) = (go(&mut g, to, s.result, moved), go(&mut g, to, *b, moved));
                loop { match to.n(b) { AN::Unfold(STATED | INLINE, e) => b = e, AN::Ann(_, e) if matches!(to.n(e), AN::Unfold(STATED, _)) => b = e, _ => break } }
                let r = if to.inferable(b) { b } else { to.optional(t, b) };
                f.done.insert(a, r);
                return r;
            }
            macro_rules! go { ($x:expr) => { go(f, to, $x, moved) } }
            macro_rules! all { ($l:expr) => {{ let xs: Vec<A> = o.lists[$l as usize].iter().map(|&x| go!(x)).collect(); to.list(&xs) }} }
            macro_rules! sym { ($s:expr) => { to.sym(o.text($s)) } }
            let n = match o.n(a) {
                AN::Var(v) => AN::Var(var(f, to, v)),
                AN::Global(g, l) => AN::Global(sym!(g), to.sym(&levels(f, o.text(l)))),
                AN::App(g, x) => AN::App(go!(g), go!(x)),
                AN::Named(g, m, s, x) => AN::Named(go!(g), m, sym!(s), go!(x)),
                AN::Lam(v, b) => AN::Lam(var(f, to, v), go!(b)),
                AN::TLam(v, t, b) => AN::TLam(var(f, to, v), go!(t), go!(b)),
                AN::Pi(m, v, t, b) => AN::Pi(m, var(f, to, v), go!(t), go!(b)),
                AN::Inst(v, b) => AN::Inst(var(f, to, v), go!(b)),
                AN::Raw(s, xs) => AN::Raw(sym!(s), all!(xs)),
                AN::Site(k, x) => AN::Site(k, go!(x)),
                AN::Mark(k, x) => AN::Mark(k, go!(x)),
                AN::Hole => AN::Hole,
                AN::Sigma(v, t, b) => AN::Sigma(var(f, to, v), go!(t), go!(b)),
                AN::Let(v, t, e, b) => AN::Let(var(f, to, v), go!(t), go!(e), go!(b)),
                AN::Ann(t, e) => AN::Ann(go!(t), go!(e)),
                AN::Proj(x, l) => AN::Proj(go!(x), sym!(l)),
                AN::Record(l, xs) => { let l: Vec<u32> = o.lists[l as usize].iter().map(|&s| sym!(s)).collect(); AN::Record(to.list(&l), all!(xs)) }
                AN::Tuple(xs) => AN::Tuple(all!(xs)),
                AN::Univ(l) => AN::Univ(to.sym(&levels(f, o.text(l)))),
                AN::Nat(n) => { let r = to.nat(o.nats[n as usize].clone()); f.done.insert(a, r); return r }
                AN::Dim(d) => AN::Dim(d),
                AN::Coe(v, xs) => AN::Coe(var(f, to, v), all!(xs)),
                AN::Unfold(k, x) => AN::Unfold(k, go!(x)),
                AN::Elim(x, ms, cs) => AN::Elim(go!(x), all!(ms), all!(cs)),
                AN::Case(c, s, b) => AN::Case(go!(c), sym!(s), go!(b)),
            };
            let r = to.mk(n);
            f.done.insert(a, r);
            r
        }
        let (mut to, mut slots, mut f) = (Out::default(), self.slots.clone(), From { o: &self.o, vars: Map::default(), levels: Map::default(), done: Map::default() });
        to.blank();
        for s in &mut slots {
            for b in &mut s.binders { b.var = var(&mut f, &mut to, b.var) }
            if let Body::Record(fs) = &mut s.body { for x in fs { x.1 = var(&mut f, &mut to, x.1) } }
            for x in terms(s) { *x = go(&mut f, &mut to, *x, moved) }
        }
        (to.levels, to.sites) = (self.o.levels.clone(), self.o.sites.clone());
        Unit { o: to, slots, unfolds: self.unfolds.clone(), steps: self.steps }
    }
    /// Nothing in the slot is left to antt's look-up or tactics, and no part of it opens a definition.
    fn plain(&self, s: &Slot) -> bool {
        let (mut todo, mut seen): (Vec<A>, Set<A>) = (terms(&mut s.clone()).into_iter().map(|x| *x).collect(), Set::default());
        while let Some(a) = todo.pop() {
            if !seen.insert(a) { continue }
            if matches!(self.o.n(a), AN::Raw(..) | AN::Inst(..) | AN::Hole) || matches!(self.o.n(a), AN::Global(g, _) if self.o.text(g) == crate::clauses::CLAUSES) || matches!(self.o.n(a), AN::Unfold(k, _) if !matches!(k, OPT | STATED | INLINE) && a != s.result) { return false }
            self.o.parts(self.o.n(a), |x| todo.push(x));
        }
        true
    }
    /// Adds the codes that the slots don't use to `dropped`, which must already have all that they name. keep: nothing is added.
    pub fn analyze(&self, dropped: &mut Dropped, keep: bool) {
        let o = &self.o;
        let h = heads(o);
        let (mut stamp, mut at) = (vec![0u32; o.nodes.len()], 0);
        for s in &self.slots {
            if keep || s.mutual != 0 || !matches!(s.body, Body::Term(_)) || s.instance || !self.plain(s) { continue }
            let code = |v: V| o.vars[v as usize].depth % 2 == 1;
            let (vs, mut roots): (Vec<(V, A)>, Vec<A>) = if is_inner(s) { let (vs, t, b) = inner(o, s); (vs, vec![t, b]) } else {
                (s.binders.iter().map(|b| (b.var, b.ty)).collect(), terms(&mut s.clone()).into_iter().skip(s.binders.len()).map(|x| *x).collect())
            };
            if !vs.iter().any(|v| code(v.0)) { continue }
            roots.extend(vs.iter().filter(|v| !code(v.0)).map(|v| v.1));
            at += 1;
            let (mut todo, mut used, mut seen): (_, Set<V>, Map<u32, Option<&Drop>>) = (roots, Set::default(), Map::default());
            while let Some(a) = todo.pop() {
                if std::mem::replace(&mut stamp[a as usize], at) == at { continue }
                match o.n(a) {
                    AN::Var(v) => if code(v) && used.insert(v) { todo.extend(vs.iter().filter(|b| b.0 == v).map(|b| b.1)) },
                    n @ (AN::App(f, x) | AN::Named(f, _, _, x)) => {
                        let (g, k) = h[f as usize];
                        todo.push(f);
                        if g == NONE || !seen.entry(g).or_insert_with(|| dropped.get(o.text(g))).is_some_and(|d| d.has(o, n, k)) { todo.push(x) }
                    }
                    AN::Ann(_, e) if matches!(o.n(e), AN::Unfold(STATED, _)) => todo.push(e),
                    n => { o.parts(n, |x| todo.push(x)); }
                }
            }
            let d: Vec<bool> = vs.iter().map(|v| code(v.0) && !used.contains(&v.0)).collect();
            let named: Vec<String> = s.binders.iter().zip(&d).filter(|x| *x.1 && x.0.mode != Mode::Explicit).map(|x| x.0.name.clone()).collect();
            let all = d.iter().filter(|&&x| x).count();
            if all > 0 && (named.len() == all || named.is_empty() && s.kind == "aux") { dropped.insert(s.name.clone(), Drop { at: d, named }); }
        }
    }
}
