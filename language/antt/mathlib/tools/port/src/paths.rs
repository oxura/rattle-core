// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts along the steps that antt does not take by itself. A conversion of Lean's is replayed: what is soft is left to antt, a hard step
//! is a lemma of base, and a congruence is a line, the term over locals that move. All terms here are typed by soft steps, but for proofs.
use crate::base;
use crate::env::*;
use crate::fail;
use crate::kernel::*;
use crate::out::*;
use crate::sig::EL;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;

/// Why val t and val s are equal: by conversion, by a path in their type, by a path between the points (type, term).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Ev { Refl, Path(A), Het(A) }
#[derive(Default)]
pub struct Memo { opens: Option<bool>, eq: Map<(E, E), (Ev, T)>, whnf: Map<(E, bool), (E, Ev, T)>, dims: Map<u32, V>, untwin: Map<E, E>, wide: Map<E, bool>, depth: u32,
    /// The paths that are laws at their arguments.
    laws: Set<A>,
    /// In a theorem's body.
    pub theorem: bool, /** the walk may open boxed types */ full: bool, opened: u32 }
impl Memo {
    pub fn forget(&mut self) { *self = Memo { theorem: self.theorem, ..Memo::default() } }
    pub fn retain(&mut self, keep: impl Fn(A) -> bool) {
        let ev = |e: &Ev| match *e { Ev::Refl => true, Ev::Path(a) | Ev::Het(a) => keep(a) };
        self.eq.retain(|_, x| ev(&x.0)); self.whnf.retain(|_, x| ev(&x.1));
    }
}
/// The local x goes from one term to another; path at a dimension is its value.
struct Move { x: E, from: E, to: E, path: A }
/// The locals that move have levels above base.
struct Motion { base: u32, mv: Vec<Move> }
/// Where an argument goes.
#[derive(Clone, Copy)]
enum To { Follow, At(E), By(E, Ev) }

/// term has the type 'from' (El of it, for a proof), and Lean finds from and to equal with the hard trace t.
pub fn cast(tr: &mut Tr, term: A, from: E, to: E, proof: bool, t: T) -> A {
    if !proof {
        if let Some(t) = tr.cx.bearable(t) { tr.cx.push(t); return term }
        let n = tr.cx.needs(t);
        fail!("hard-data", "{:?}: {} ≟ {}", n.hard, tr.cx.show(from, 3), tr.cx.show(to, 3))
    }
    if let Some(r) = tr.heq_move(term, from, to) { return r }
    let m = tr.cx.mark();
    let ev = tr.watched(from, to, |tr| tr.eq(from, to));
    let t = tr.cx.take(m);
    if ev == Ev::Refl { return tr.opened(term, t).unwrap_or_else(|| { tr.cx.push(t); term }) }
    let Some(k) = tr.local(t) else { tr.cx.push(t); return tr.closing(m, |tr| tr.carry(term, from, to, ev)) };
    let p = tr.as_path(ev, from, to);
    let p = tr.unfold_in(k, p);
    tr.carry(term, from, to, Ev::Path(p))
}
/// A proof of 'from', which is 'to' by soft steps over large numerals.
pub fn over_numerals(tr: &mut Tr, term: A, from: E, to: E) -> Option<A> {
    let ev = tr.at_variables(from, to);
    (ev != Ev::Refl).then(|| tr.carry(term, from, to, ev))
}
/// An equation that holds by rfl through a hard step: the path between its sides.
pub fn refl(tr: &mut Tr, p: E, s: crate::sig::Sh) -> Option<A> {
    let (f, xs) = tr.cx.spine(p);
    if tr.cx.head_const(f) != Some(tr.known.eq) || xs.len() != 3 || xs[1] == xs[2] || tr.cx.is_prop(xs[0]) { return None }
    let m = tr.cx.mark();
    let yes = tr.cx.defeq(xs[1], xs[2]);
    let t = tr.cx.take(m);
    if !yes || !tr.cx.is_hard(t) { return None }
    let ev = tr.watched(xs[1], xs[2], |tr| tr.eq(xs[1], xs[2]));
    tr.has_type(xs[1], xs[0]);
    let (h, path) = (tr.as_path(ev, xs[1], xs[2]), tr.sh(crate::sig::Shape::Path));
    let h = tr.closing(m, |tr| tr.by_laws(h, xs[1], xs[2]).unwrap_or(h));
    Some(if s == EL { tr.to_el(h, path, p) } else { h })
}
/// The proof term of t, as a proof of the weak head normal form of t.
pub fn cast_whnf(tr: &mut Tr, term: A, t: E, proof: bool) -> (A, E) {
    if !proof { fail!("hard-data", "whnf {}", tr.cx.show(t, 3)) }
    let (mut w, mut ev) = tr.watched(t, t, |tr| tr.whnf_ev(t));
    if boxes() && !matches!(tr.cx.n(w), Pi(..)) && !tr.cx.head_const(w).is_some_and(|c| ci(c).kind == CK::Ind) {
        let was = std::mem::replace(&mut tr.l.paths.full, true);
        (w, ev) = tr.whnf_ev(t);
        tr.l.paths.full = was;
    }
    (tr.carry(term, t, w, ev), w)
}

impl Tr {
    /// In a readable proof, where t has the type of morphisms, which stops the look-up of codes: the shut types, heads and casts of t,
    /// as the index of an Unfold. The rest is pushed. After a dozen such steps the names go on the line.
    fn local(&mut self, t: T) -> Option<u32> {
        if t == 0 || !self.l.dec.on || !self.l.dec.rw.local || !self.l.paths.theorem || self.l.paths.opened >= 12 || self.open.is_none() { return None }
        let here = |c: Name| sealed(c) && (env().heads.contains(&c) || env().casts.contains(&c) || env().former(decl(c).ty) == Some(true));
        let (mine, rest): (Vec<E>, Vec<E>) = self.cx.needs(t).unfold.into_iter().partition(|&e| here(self.cx.head_const(e).unwrap()));
        if !mine.iter().any(|&e| { let c = self.cx.head_const(e).unwrap(); show(c).starts_with("Quiver.Hom") || self.l.dec.wide && shut_type(c) }) { return None }
        let [mine, rest] = [mine, rest].map(|v| v.into_iter().fold(0, |r, e| { let k = self.cx.unfold_trace(e); self.cx.union(r, k) }));
        let items = self.items_of(mine);
        let mut names = crate::pretty::short_line(&self.line(&items));
        names.retain(|n| crate::dec::has_slot(n));
        if names.is_empty() { return None }
        self.cx.push(rest);
        self.l.paths.opened += 1;
        let all = &mut self.l.split.unfolds;
        Some(all.iter().position(|u| *u == names).unwrap_or_else(|| { all.push(names); all.len() - 1 }) as u32)
    }
    /// The proof h, for a place whose type is its own by the soft trace t.
    pub fn opened(&mut self, h: A, t: T) -> Option<A> {
        let k = self.local(t)?;
        Some(self.unfold_in(k, h))
    }
    fn unfold_in(&mut self, k: u32, h: A) -> A {
        let mut xs: Vec<A> = self.l.split.unfolds[k as usize].clone().iter().map(|n| self.l.o.global(n, "")).collect();
        let text = format!("cunfold {} in $:", vec!["$g"; xs.len()].join(" "));
        xs.push(h);
        self.l.o.raw(&text, &xs)
    }
    /// What a checked proof still needs of these for its own data and lines.
    pub fn opened_whole(&mut self, a: A, t: T) -> (A, T) {
        let m = self.cx.mark();
        match self.local(t) { Some(k) => (self.unfold_in(k, a), self.cx.take(m)), None => (a, t) }
    }
    /// check, and where data meet a hard step, check of the repaired term.
    pub fn check_repaired(&mut self, e: E, p: E, s: crate::sig::Sh) -> A {
        let (m, aux) = (self.cx.mark(), self.l.aux.len());
        self.l.paths.theorem = true;
        match attempt(|| self.check(e, p, s)) {
            Ok(a) => a,
            Err(f) if f.kind == "hard-data" => {
                self.cx.drop_to(m);
                self.l.give_up(aux);
                (self.l.in_proof, self.l.paths.depth, self.cx.k.mode) = (true, 0, 0);
                let e = self.cx.repair(e, None);
                self.check(e, p, s)
            }
            Err(f) => std::panic::resume_unwind(Box::new(f)),
        }
    }
    fn watched<R>(&mut self, a: E, b: E, f: impl FnOnce(&mut Tr) -> R) -> R {
        static LOG: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| logs("paths"));
        if !*LOG { return f(self) }
        let (name, t0, s0, n0) = (crate::level::show_item(self.l.item), std::time::Instant::now(), self.cx.k.steps, self.l.o.nodes.len());
        eprintln!("cast in {name}: {} ≟ {}", self.cx.show(a, 3), self.cx.show(b, 3));
        let r = f(self);
        eprintln!("done in {name}: {} ms, {} steps, {} nodes", t0.elapsed().as_millis(), self.cx.k.steps - s0, self.l.o.nodes.len() - n0);
        r
    }
    /// f, where what was traced since m is the need of a path. If simp stands for the path, ℤ opens for what it leaves.
    fn closing(&mut self, m: usize, f: impl FnOnce(&mut Tr) -> A) -> A {
        let t = self.cx.take(m);
        let rest = if self.l.dec.on && !self.l.sites.frozen && !self.int_on_line() { self.cx.without_int(t) } else { None };
        self.l.paths.opens = rest.map(|_| false);
        let r = f(self);
        let t = if self.l.paths.opens.take() == Some(true) { rest.unwrap() } else { t };
        self.cx.push(t);
        r
    }
    /// From a ≍ b to a' ≍ b', by each side.
    fn heq_move(&mut self, term: A, from: E, to: E) -> Option<A> {
        let ((f, xs), (g, ys)) = (self.cx.spine(from), self.cx.spine(to));
        if !self.cx.is(f, "HEq") || f != g || xs.len() != 4 || ys.len() != 4 || self.cx.is_prop(xs[0]) || !self.cx.quiet(|c| (0..4).all(|i| c.defeq(xs[i], ys[i]))) { return None }
        for (x, t) in [(xs[1], xs[0]), (xs[3], xs[2]), (ys[1], ys[0]), (ys[3], ys[2])] { self.has_type(x, t) }
        let [p, q] = [1, 3].map(|i| { let ev = self.eq(xs[i], ys[i]); let h = self.as_het(ev, xs[i], ys[i]); self.as_line(h) });
        let l = self.alev(xs[0]);
        Some(self.l.o.call("L-heq", &l, &[p, q, term]))
    }
    fn carry(&mut self, term: A, from: E, to: E, ev: Ev) -> A {
        if ev == Ev::Refl { return term }
        let p = self.as_path(ev, from, to);
        if let Some(r) = self.by_laws(p, from, to).and_then(|r| self.by_enc2("via", EL, to, EL, from, &[term, r])) { return r }
        if !self.numeric(&[from, to]) && !self.long(&[p]) && self.l.o.inferable(p) { let line = matches!(self.l.o.n(p), AN::App(f, _) if matches!(self.l.o.n(f), AN::App(g, _) if matches!(self.l.o.n(g), AN::Global(s, _) if self.l.o.text(s) == "P-line"))) || matches!(self.l.o.n(p), AN::Ann(..)); let p = if line { self.bare_line(p) } else { self.as_line(p) }; return self.l.o.call("L-move", "", &[p, term]) }
        let (a, b) = (self.val(from), self.val(to));
        self.l.o.call("El-cast", "", &[a, b, p, term])
    }
    fn softly<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { self.cx.in_mode(SOFT, f) }
    fn oracle<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { let m = if boxes() && !self.l.paths.full { SHUT } else { 0 }; self.cx.quiet(|c| c.in_mode(m, f)) }
    /// For terms of one type.
    fn easy(&mut self, a: E, b: E) -> bool { self.cx.easy(a, b) }
    fn must(&mut self, a: E, b: E, why: &str) { if !self.cx.bears(a, b) { fail!("paths", "{why}: {} ≟ {}", self.cx.show(a, 4), self.cx.show(b, 4)) } }
    fn has_type(&mut self, a: E, t: E) { let u = self.cx.infer(a); self.must(u, t, "type") }
    fn one_type(&mut self, a: E, b: E) { if a != b { let u = self.cx.infer(b); self.has_type(a, u) } }
    fn type_whnf(&mut self, e: E) -> E { let t = self.cx.infer(e); self.softly(|c| c.whnf(t)) }

    fn deeper(&mut self, t: E, s: E) {
        self.cx.tick();
        self.l.paths.depth += 1;
        if self.l.paths.depth > 5000 { fail!("paths", "deep: {} ≟ {}", self.cx.show(t, 4), self.cx.show(s, 4)) }
    }

    // Evidence
    /// level, val of the type, val
    fn point(&mut self, e: E) -> (String, A, A) { let t = self.cx.infer(e); (self.alev(t), self.val(t), self.val(e)) }
    pub fn path_ty(&mut self, t: E, a: E, b: E) -> A { let (l, u, a, b) = (self.alev(t), self.ty(t), self.val(a), self.val(b)); self.base("Path", &l, &[u, a, b]) }
    fn as_path(&mut self, ev: Ev, a: E, b: E) -> A {
        match ev {
            Ev::Path(p) => p,
            Ev::Refl => {
                let t = self.cx.infer(a);
                let (l, u, x) = (self.alev(t), self.ty(t), self.val(a));
                let f = self.l.o.global("Eq-refl", &l);
                let f = self.l.o.named(f, Mode::Implicit, "α", u);
                self.l.o.app(f, x)
            }
            Ev::Het(h) if self.long(&[h]) => { self.one_type(a, b); let ((l, u, x), y) = (self.point(a), self.val(b)); self.l.o.call("H-path", &l, &[u, x, y, h]) }
            Ev::Het(h) => { self.one_type(a, b); let t = self.cx.infer(a); let (l, u, h, o) = (self.alev(t), self.val(t), self.as_line(h), self.l.o.blank()); let u = self.l.o.lam(o, u); self.l.o.call("L-on", &l, &[h, u]) }
        }
    }
    /// antt writes out the ends that it reads off a path, with nothing shared: a long path has them written.
    fn long(&self, ps: &[A]) -> bool {
        let (mut todo, mut n) = (ps.to_vec(), 0);
        while let Some(a) = todo.pop() { n += 1; if n > 1500 { return true } if a != NONE { self.l.o.parts(self.l.o.n(a), |x| todo.push(x)); } }
        false
    }
    /// The type of the points at the level of e's type, and its level.
    fn points(&mut self, e: E) -> (String, A) { let t = self.cx.infer(e); let (s, l) = (self.cx.infer(t), self.alev(t)); (self.alev(s), self.l.o.global("Point", &l)) }
    /// A path as a function of the dimension.
    fn as_line(&mut self, p: A) -> A {
        let i = self.dim(self.l.o.depth(p) / 2 + 1);
        let x = self.l.o.var(i);
        let x = self.l.o.app(p, x);
        self.l.o.lam(i, x)
    }
    /// The same, for a line of types or propositions, which serves once.
    fn bare_line(&mut self, p: A) -> A {
        match self.l.o.n(p) { AN::App(_, l) | AN::Ann(_, l) if matches!(self.l.o.n(l), AN::Lam(v, _) if self.l.paths.dims.values().any(|&i| i == v)) => l, _ => self.as_line(p) }
    }
    fn dim(&mut self, base: u32) -> V {
        if let Some(&i) = self.l.paths.dims.get(&base) { return i }
        let i = self.l.o.new_var("i", base * 2);
        self.l.o.vars[i as usize].ty = self.l.o.global("𝕀", "");
        self.l.paths.dims.insert(base, i);
        i
    }
    /// Numbers are at hand: the ends are written, so that antt meets their own text.
    fn numeric(&mut self, es: &[E]) -> bool { es.iter().any(|&e| self.wide(e) || self.untwinned(e) != e) }
    fn as_het(&mut self, ev: Ev, a: E, b: E) -> A {
        match ev {
            Ev::Het(h) => h,
            Ev::Refl => { let (l, u, x) = self.point(a); self.l.o.call("H-refl", &l, &[u, x]) }
            Ev::Path(p) if self.long(&[p]) => { let ((l, u, x), y) = (self.point(a), self.val(b)); self.l.o.call("H-of", &l, &[u, x, y, p]) }
            Ev::Path(p) => { let t = self.cx.infer(a); let (l, u, p) = (self.alev(t), self.val(t), self.as_line(p)); self.l.o.call("L-in", &l, &[u, p]) }
        }
    }
    fn sym(&mut self, ev: Ev, a: E, b: E) -> Ev {
        match ev {
            Ev::Refl => ev,
            Ev::Path(p) if !self.numeric(&[a, b]) && !self.long(&[p]) => { let t = self.cx.infer(a); let (l, u, p) = (self.alev(t), self.ty(t), self.as_line(p)); Ev::Path(self.l.o.call("L-back", &l, &[u, p])) }
            Ev::Path(p) => { let t = self.cx.infer(a); let (l, u, x, y) = (self.alev(t), self.ty(t), self.val(a), self.val(b)); Ev::Path(self.l.o.call("P-sym", &l, &[u, x, y, p])) }
            Ev::Het(h) if self.long(&[h]) => { let ((l, u, x), (_, v, y)) = (self.point(a), self.point(b)); Ev::Het(self.l.o.call("H-sym", &l, &[u, x, v, y, h])) }
            Ev::Het(h) => { let ((l, u), h) = (self.points(a), self.as_line(h)); Ev::Het(self.l.o.call("L-back", &l, &[u, h])) }
        }
    }
    fn trans(&mut self, a: E, p: Ev, b: E, q: Ev, c: E) -> Ev {
        match (p, q) {
            (Ev::Refl, r) | (r, Ev::Refl) => r,
            (Ev::Path(p), Ev::Path(q)) => {
                let t = self.cx.infer(a);
                if !self.numeric(&[a, b, c]) && !self.long(&[p, q]) { let (l, xs) = (self.alev(t), [self.ty(t), self.as_line(p), self.as_line(q)]); return Ev::Path(self.l.o.call("L-then", &l, &xs)) }
                let (l, u, x, y, z) = (self.alev(t), self.ty(t), self.val(a), self.val(b), self.val(c));
                Ev::Path(self.l.o.call("P-trans", &l, &[u, x, y, z, p, q]))
            }
            _ => {
                let (p, q) = (self.as_het(p, a, b), self.as_het(q, b, c));
                if self.long(&[p, q]) { let ((l, u, x), (_, v, y), (_, w, z)) = (self.point(a), self.point(b), self.point(c)); return Ev::Het(self.l.o.call("H-trans", &l, &[u, x, v, y, w, z, p, q])) }
                let ((l, u), p, q) = (self.points(a), self.as_line(p), self.as_line(q));
                Ev::Het(self.l.o.call("L-then", &l, &[u, p, q]))
            }
        }
    }

    // Lines
    fn motion(&mut self, es: &[E]) -> Motion { Motion { base: self.cx.above(es), mv: vec![] } }
    fn end(&mut self, mo: &Motion, e: E, to: bool) -> E {
        if self.cx.level(e) <= mo.base { return e }
        let (xs, ys): (Vec<E>, Vec<E>) = mo.mv.iter().map(|m| (m.x, if to { m.to } else { m.from })).unzip();
        self.cx.subst(e, &xs, &ys)
    }
    /// λ i. body, under the moving locals that es name.
    fn dim_line(&mut self, mo: &Motion, es: &[E], body: A) -> A {
        let (mut todo, mut seen) = (es.to_vec(), Set::default());
        while let Some(e) = todo.pop() {
            if self.cx.level(e) <= mo.base || !seen.insert(e) { continue }
            if let Local(_, t, _) = self.cx.n(e) { todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
        }
        let i = self.dim(mo.base);
        let (iv, mut r) = (self.l.o.var(i), body);
        for m in mo.mv.iter().rev() {
            if !seen.contains(&m.x) { continue }
            let (v, t, x) = (self.v(m.x, false), self.local_ty(m.x, false), self.l.o.app(m.path, iv));
            r = self.l.o.mk(AN::Let(v, t, x, r));
        }
        self.l.o.lam(i, r)
    }
    /// The line of e, whose type t does not move.
    fn plain_line(&mut self, mo: &Motion, e: E, t: E) -> (E, E, A) {
        let (a, b, v) = (self.end(mo, e, false), self.end(mo, e, true), self.val(e));
        self.has_type(a, t); self.has_type(b, t);
        let l = self.dim_line(mo, &[e], v);
        // ends that are written already cost a name, and spare antt the writing of them
        if !self.numeric(&[a, b]) && !self.long(&[l]) && !(self.has_val(a) && self.has_val(b)) { let (k, u) = (self.alev(t), self.ty(t)); return (a, b, self.l.o.call("P-line", &k, &[u, l])) }
        let u = self.path_ty(t, a, b);
        (a, b, self.l.o.mk(AN::Ann(u, l)))
    }
    fn finish(&mut self, mo: &Motion, e: E) -> (E, E, Ev) {
        if self.cx.level(e) <= mo.base { return (e, e, Ev::Refl) }
        let t = self.cx.infer(e);
        let t0 = self.end(mo, t, false);
        if t == t0 || self.cx.bounded(3000, |c| c.in_mode(SOFT, |c| c.deq(t, t0))) == Some(true) { let (a, b, p) = self.plain_line(mo, e, t0); return (a, b, Ev::Path(p)) }
        let (a, b, t1) = (self.end(mo, e, false), self.end(mo, e, true), self.end(mo, t, true));
        self.has_type(a, t0); self.has_type(b, t1);
        let ((_, u, x), (l, h)) = (self.point(e), self.points(a));
        let body = self.l.o.tuple(&[u, x]);
        let r = self.dim_line(mo, &[e, t], body);
        if self.long(&[r]) || [t0, a, t1, b].iter().all(|&x| self.has_val(x)) {
            let (xs, l) = ([t0, a, t1, b].map(|x| self.val(x)), self.alev(t0));
            let h = self.l.o.call("H", &l, &xs);
            return (a, b, Ev::Het(self.l.o.mk(AN::Ann(h, r))));
        }
        (a, b, Ev::Het(self.l.o.call("P-line", &l, &[h, r])))
    }
    /// A local of the type d that goes from a to b; a itself if nothing moves.
    fn moving(&mut self, mo: &mut Motion, d: E, a: E, b: E, ev: Ev) -> E {
        let still = self.cx.level(d) <= mo.base;
        if still && ev == Ev::Refl { return a }
        let path = if still { self.has_type(a, d); self.as_path(ev, a, b) } else {
            let s = self.cx.infer(d);
            let s = self.softly(|c| c.whnf(s));
            let (d0, d1, l) = self.plain_line(mo, d, s);
            self.has_type(a, d0); self.has_type(b, d1);
            let h = self.as_het(ev, a, b);
            let lev = self.alev(d0);
            if self.long(&[l, h]) { let xs = [self.val(d0), self.val(a), self.val(d1), self.val(b), l, h]; self.l.o.call("H-over", &lev, &xs) } else { let xs = [self.as_line(h), self.bare_line(l)]; self.l.o.call("L-on", &lev, &xs) }
        };
        let x = self.cx.local(mo.base + 1 + mo.mv.len() as u32, d, DATA);
        mo.mv.push(Move { x, from: a, to: b, path });
        x
    }
    fn moving_proof(&mut self, mo: &mut Motion, d: E, a: E, b: E) -> E {
        if self.cx.level(d) <= mo.base { return a }
        let z = self.cx.lzero();
        let s = self.cx.mk(Sort(z));
        let (d0, d1, l) = self.plain_line(mo, d, s);
        let h = self.check(a, d0, EL);
        let path = if self.long(&[l]) { let xs = [self.val(d0), self.val(d1), l, h]; self.l.o.call("El-over", "", &xs) } else { let l = self.bare_line(l); self.l.o.call("L-over", "", &[l, h]) };
        let x = self.cx.local(mo.base + 1 + mo.mv.len() as u32, d, proof_tag(EL));
        mo.mv.push(Move { x, from: a, to: b, path });
        x
    }
    /// The family λ x : X. B over the motion, for the Π-types p and q: the Π-type over moving locals.
    fn moving_pi(&mut self, mo: &mut Motion, p: E, q: E) -> E {
        let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(p), self.cx.n(q)) else { fail!("paths", "no function: {} and {}", self.cx.show(p, 3), self.cx.show(q, 3)) };
        let (u, ev) = (self.cx.sort_of(a), self.eq(a, a2));
        let su = self.cx.mk(Sort(u));
        let x = self.moving(mo, su, a, a2, ev);
        if self.cx.loose(b) == 0 && self.cx.loose(b2) == 0 {
            let (v, ev) = (self.cx.sort_of(b), self.eq(b, b2));
            let sv = self.cx.mk(Sort(v));
            let y = self.moving(mo, sv, b, b2, ev);
            return self.cx.remk(p, Pi(x, y));
        }
        let (f, g) = (self.cx.remk(p, Lam(a, b)), self.cx.remk(q, Lam(a2, b2)));
        let y = self.cx.local(mo.base, a, 0);
        let by = self.cx.inst(b, &[y]);
        let v = self.cx.sort_of(by);
        let sv = self.cx.mk(Sort(v));
        let (d, ev) = (self.cx.mk(Pi(x, sv)), self.eq(f, g));
        let y = self.moving(mo, d, f, g, ev);
        if y == f { return p }
        let v0 = self.cx.mk(Var(0));
        let r = self.cx.app(y, v0);
        self.cx.remk(p, Pi(x, r))
    }
    /// A function that goes from f to g, and its type as a Π.
    fn moving_fun(&mut self, mo: &mut Motion, f: E, g: E, ev: Ev) -> (E, E) {
        let p = self.type_whnf(f);
        let d = if let Ev::Het(_) = ev { let q = self.type_whnf(g); self.moving_pi(mo, p, q) } else { p };
        (self.moving(mo, d, f, g, ev), d)
    }
    fn lean_cast(&mut self, a: E, d: E) -> E { self.cx.lean_cast(a, d) }
    /// f, a term over the motion, at arguments that go from xs to ys.
    fn moving_args(&mut self, mo: &mut Motion, mut f: E, xs: &[E], ys: &[To]) -> E {
        let mut t = self.cx.infer(f);
        for (&a, &y) in xs.iter().zip(ys) {
            if !matches!(self.cx.n(t), Pi(..)) { t = self.softly(|c| c.whnf(t)) }
            if !matches!(self.cx.n(t), Pi(..)) {
                let (g, h, ev) = self.finish(mo, f);
                mo.mv.clear();
                (f, t) = self.moving_fun(mo, g, h, ev);
            }
            let Pi(d, b) = self.cx.n(t) else { fail!("paths", "no function: {}", self.cx.show(t, 4)) };
            let z = if self.cx.is_prop(d) { self.moving_proof(mo, d, a, match y { To::Follow => a, To::At(y) | To::By(y, _) => y }) } else {
                let (y, ev) = match y {
                    To::By(y, ev) => (y, ev),
                    To::At(y) => (y, self.eq(a, y)),
                    To::Follow => {
                        let (u, d1) = (self.cx.infer(a), self.end(mo, d, true));
                        if self.cx.level(d) <= mo.base || self.cx.bears(u, d1) { (a, Ev::Refl) } else {
                            let y = self.lean_cast(a, d1);
                            let ev = self.k_het(y);
                            (y, self.sym(ev, y, a))
                        }
                    }
                };
                self.moving(mo, d, a, y, ev)
            };
            f = self.cx.app(f, z);
            t = self.cx.inst(b, &[z]);
        }
        f
    }
    /// f xs goes to g ys.
    fn along(&mut self, f: E, g: E, ev: Ev, xs: &[E], ys: &[To]) -> (E, Ev) {
        if xs.is_empty() { return (g, ev) }
        let mut all = vec![f, g];
        all.extend(xs);
        all.extend(ys.iter().filter_map(|y| match *y { To::Follow => None, To::At(y) | To::By(y, _) => Some(y) }));
        let mut mo = self.motion(&all);
        let h = if ev == Ev::Refl { g } else { self.moving_fun(&mut mo, f, g, ev).0 };
        let e = self.moving_args(&mut mo, h, xs, ys);
        let (a, b, ev) = self.finish(&mo, e);
        let from = self.cx.apps(f, xs);
        self.one_type(a, from);
        (b, ev)
    }
    fn follow(&mut self, f: E, g: E, ev: Ev, xs: &[E]) -> (E, Ev) { self.along(f, g, ev, xs, &vec![To::Follow; xs.len()]) }
    fn congr(&mut self, t: E, s: E) -> Ev {
        let ((f, xs), (g, ys)) = (self.cx.spine(t), self.cx.spine(s));
        let ev = match (self.cx.n(f), self.cx.n(g)) { (Const(c, _), Const(d, _)) if c == d => Ev::Refl, _ => self.eq(f, g) };
        let ys: Vec<To> = ys.iter().map(|&y| To::At(y)).collect();
        let (b, ev) = self.along(f, g, ev, &xs, &ys);
        self.one_type(b, s);
        ev
    }
    fn proj_line(&mut self, s: Name, i: u32, x: E, y: E, ev: Ev) -> (E, Ev) {
        if ev == Ev::Refl { return (self.cx.mk(Proj(s, i, y)), ev) }
        let mut mo = self.motion(&[x, y]);
        let mut d = self.type_whnf(x);
        if let Ev::Het(_) = ev {
            let u = self.type_whnf(y);
            let ((f, ps), (_, qs)) = (self.cx.spine(d), self.cx.spine(u));
            let qs: Vec<To> = qs.iter().map(|&y| To::At(y)).collect();
            d = self.moving_args(&mut mo, f, &ps, &qs);
        }
        let z = self.moving(&mut mo, d, x, y, ev);
        let e = self.cx.mk(Proj(s, i, z));
        let (_, b, ev) = self.finish(&mo, e);
        (b, ev)
    }
    fn lam_congr(&mut self, t: E, s: E) -> Ev {
        let (Lam(a, b), Lam(a2, b2)) = (self.cx.n(t), self.cx.n(s)) else { unreachable!() };
        let tag = self.first_tag(a);
        let x = self.fresh(t, a, tag, &[t, s]);
        let bx = self.cx.inst(b, &[x]);
        let (tb, v) = (self.cx.infer(bx), self.v(x, false));
        let ev = self.eq(a, a2);
        if ev != Ev::Refl {
            let (p, y) = (self.as_path(ev, a, a2), self.fresh(s, a2, tag, &[t, s]));
            let (fam, f, lb) = (self.val(tb), self.val(t), self.alev(tb));
            let fam = self.l.o.lam(v, fam);
            let (va, va2) = (self.val(a), self.val(a2));
            let (back, h) = if tag != DATA { (y, self.l.o.call("H-back⁰", &lb, &[va, va2, p, fam, f])) } else {
                let back = self.lean_cast(y, a);
                let ev = self.k_het(back);
                let (k, vb, w) = (self.as_het(ev, back, y), self.val(back), self.v(y, false));
                let (k, vb, l) = (self.l.o.lam(w, k), self.l.o.lam(w, vb), format!("{}, {lb}", self.alev(a)));
                (back, self.l.o.call("H-back", &l, &[va, va2, p, fam, f, vb, k]))
            };
            let u = self.cx.inst(b, &[back]);
            let (tu, tw) = (self.cx.infer(u), self.cx.subst(tb, &[x], &[back]));
            self.must(tu, tw, "type");
            let u = self.cx.bind(Lam, &[y], u);
            let r = self.lam_congr(u, s);
            return self.trans(t, Ev::Het(h), u, r, s);
        }
        let cx = self.cx.inst(b2, &[x]);
        let ev = self.eq(bx, cx);
        let l = format!("{}, {}", self.alev(a), self.alev(tb));
        let (f, g) = (self.val(t), self.val(s));
        match ev {
            Ev::Refl => ev,
            Ev::Path(p) => {
                let (ta, fam) = (self.ty(a), self.ty(tb));
                let (fam, p) = (self.l.o.lam(v, fam), self.l.o.lam(v, p));
                Ev::Path(self.l.o.call("P-funext", &l, &[ta, fam, f, g, p]))
            }
            Ev::Het(h) => {
                let tc = self.cx.infer(cx);
                let va = if tag == DATA { self.val(a) } else { let p = self.val(a); self.l.o.call("El-U", "", &[p]) };
                let (fb, fc) = (self.val(tb), self.val(tc));
                let (fb, fc, h) = (self.l.o.lam(v, fb), self.l.o.lam(v, fc), self.l.o.lam(v, h));
                Ev::Het(self.l.o.call("H-funext", &l, &[va, fb, fc, f, g, h]))
            }
        }
    }

    // Hard steps
    /// The arguments of the text of a base constant's use.
    fn text_args(&mut self, e: E) -> (String, Vec<A>) {
        let (mut a, mut r) = (self.val(e), vec![]);
        loop {
            match self.l.o.n(a) {
                AN::App(f, x) | AN::Named(f, _, _, x) => { r.push(x); a = f }
                AN::Global(_, l) => { r.reverse(); return (self.l.o.text(l).to_string(), r) }
                _ => fail!("paths", "text of {}", self.cx.show(e, 2)),
            }
        }
    }
    fn lemma(&mut self, f: E, part: &str) -> String {
        let Const(c, ls) = self.cx.n(f) else { unreachable!() };
        let u = self.use_sig(c, ls).0;
        match base::row(u.item, part) { Some(r) => r.antt.clone(), None => fail!("hard-proof", "no {part} lemma for {}", show(c)) }
    }
    /// r is Eq.rec α a motive m b t, and is m.
    fn k_het(&mut self, r: E) -> Ev {
        let xs = self.cx.spine(r).1;
        let (l, a) = self.text_args(r);
        let m = self.val(xs[2]);
        let t = self.cx.infer(xs[3]);
        let Const(_, ls) = self.cx.n(self.cx.head(r)) else { unreachable!() };
        let u = self.cx.ls(ls)[1];
        let h = self.cx.call("Eq.refl", &[u], &[xs[0], xs[1]]);
        let want = self.cx.beta(xs[2], &[xs[1], h]);
        self.must(t, want, "type");
        Ev::Het(self.l.o.call("Eq-rec-H", &l, &[a[0], a[1], a[2], m, a[4], a[5], a[6]]))
    }
    fn k_step(&mut self, f: E, rec: &Rec, xs: &[E]) -> Option<(E, Ev)> {
        let (mi, first) = (rec.major(), rec.params + rec.motives + rec.minors);
        let (r, m, rest) = (self.cx.apps(f, &xs[..=mi]), xs[first - 1], &xs[mi + 1..]);
        let goal: Vec<E> = xs[..rec.params].iter().rev().take(rec.indices).rev().copied().collect();
        let lemma = self.lemma(f, "K");
        let plain = |tr: &mut Tr, r: E| {
            let (l, mut a) = tr.text_args(r);
            // the lemma takes no index: b, or β and b with β's code if α has one
            let t = a.pop().unwrap();
            a.truncate(if rec.indices == 1 || a.len() == 8 { 5 } else { 4 });
            a.push(t);
            tr.one_type(r, m);
            Ev::Path(tr.l.o.call(&lemma, &l, &a))
        };
        let mark = self.cx.mark();
        let ev = if (0..rec.indices).all(|i| self.cx.bears(xs[first + i], goal[i])) { plain(self, r) } else {
            self.cx.drop_to(mark);
            if !rest.is_empty() { let t = self.type_whnf(m); if !matches!(self.cx.n(t), Pi(..)) { self.cx.drop_to(mark); return None } }
            if rec.indices == 1 { self.k_het(r) } else {
                let mut ys = vec![To::Follow; mi + 1];
                for i in 0..rec.indices { ys[first + i] = To::At(goal[i]) }
                let (r2, ev) = self.along(f, f, Ev::Refl, &xs[..=mi], &ys);
                let k = plain(self, r2);
                self.trans(r, ev, r2, k, m)
            }
        };
        Some(self.follow(r, m, ev, rest))
    }
    fn acc_step(&mut self, f: E, c: Name, rec: &Rec, xs: &[E]) -> (E, Ev) {
        let lemma = self.lemma(f, "iota");
        let Const(_, ls) = self.cx.n(f) else { unreachable!() };
        let ls = self.cx.ls(ls);
        let (r, a, t) = (self.cx.apps(f, &xs[..6]), xs[4], xs[5]);
        let (intro, fs) = (self.cx.konst(rec.rules[0].ctor, &ls[1..]), self.cx.spine(t).1);
        let g = self.cx.apps(intro, &[xs[0], xs[1], a]);
        let g = self.cx.infer(g);
        let Pi(p, _) = self.cx.n(g) else { unreachable!() };
        let h = if self.cx.head(t) == intro { fs[3] } else {
            let (ys, _) = self.cx.open_pis(p, self.cx.above(xs), 2);
            let h = self.cx.call("Acc.inv", &ls[1..], &[xs[0], xs[1], a, ys[0], t, ys[1]]);
            self.cx.bind(Lam, &ys, h)
        };
        let rhs = self.cx.import(rec.rules[0].rhs, &decl(c).levels, &ls);
        let u = self.cx.beta(rhs, &[xs[0], xs[1], xs[2], xs[3], a, h]);
        let (l, mut v) = self.text_args(r);
        let h = self.check(h, p, EL);
        v.insert(5, h);
        self.one_type(r, u);
        let ev = Ev::Path(self.l.o.call(&lemma, &l, &v));
        self.follow(r, u, ev, &xs[6..])
    }
    /// The major of f xs goes to its normal form.
    fn major_step(&mut self, f: E, xs: &[E], mi: usize, params: usize, indices: usize) -> Option<(E, Ev)> {
        let (w, ev) = self.whnf_ev(xs[mi]);
        if ev == Ev::Refl { return None }
        let mut ys = vec![To::Follow; xs.len()];
        let (t, u) = (self.cx.infer(xs[mi]), self.cx.infer(w));
        if !self.cx.bears(t, u) {
            let u = self.softly(|c| c.whnf(u));
            let ps = self.cx.spine(u).1;
            if ps.len() != params + indices { fail!("paths", "a major's type moves: {}", self.cx.show(u, 3)) }
            for i in 0..params { ys[i] = To::At(ps[i]) }
            for i in 0..indices { ys[mi - indices + i] = To::At(ps[params + i]) }
        }
        ys[mi] = To::By(w, ev);
        Some(self.along(f, f, Ev::Refl, xs, &ys))
    }
    /// A step of whnf_core that is not soft, or that unfolds under a projection.
    fn step(&mut self, e: E, cheap: bool) -> Option<(E, Ev)> {
        // a function that is given by clauses moves with the argument that it recurses on
        if let Some((t, k)) = crate::clauses::fold_at(self, e) {
            let (f, xs) = self.cx.spine(t);
            let (w, ev) = self.whnf_ev(xs[k]);
            if ev != Ev::Refl {
                let mut ys = vec![To::Follow; xs.len()];
                if let Ev::Het(_) = ev {
                    // the arguments that stand in its written type go with it
                    let (mut d, u, mut zs) = (self.cx.infer(f), self.type_whnf(w), vec![]);
                    for i in 0..=k {
                        let (a, b) = self.cx.quiet(|c| c.ensure_pi(d));
                        zs.push(self.cx.local(i as u32 + 1, a, 0));
                        d = if i == k { self.cx.quiet(|c| c.whnf(a)) } else { self.cx.inst(b, &zs[i..]) };
                    }
                    let mut todo = vec![(d, u)];
                    while let Some((a, b)) = todo.pop() {
                        if let Some(j) = zs.iter().position(|&z| z == a) { ys[j] = To::At(b); continue }
                        let ((f, xs), (g, ws)) = (self.cx.spine(a), self.cx.spine(b));
                        if self.cx.head_const(f).is_some() && self.cx.head_const(f) == self.cx.head_const(g) && xs.len() == ws.len() { todo.extend(xs.into_iter().zip(ws)) }
                    }
                }
                ys[k] = To::By(w, ev);
                return Some(self.along(f, f, Ev::Refl, &xs, &ys));
            }
        }
        let (h, xs) = self.cx.spine(e);
        match self.cx.n(h) {
            Proj(s, i, x) => {
                self.oracle(|c| c.reduce_proj(i, x, cheap))?;
                let (mut w, mut ev) = self.whnf_ev(x);
                if let Str(k) = self.cx.n(w) {
                    let u = self.cx.str_ctor(k);
                    let (w2, ev2) = self.whnf_ev(u);
                    ev = self.trans(x, ev, u, ev2, w2);
                    w = w2
                }
                self.cx.field_of(w, i)?;
                let (p, ev) = self.proj_line(s, i, x, w, ev);
                Some(self.follow(h, p, ev, &xs))
            }
            Const(c, _) => {
                let k = ci(c);
                if !matches!(k.kind, CK::Rec | CK::Quot) { return None }
                self.oracle(|cx| cx.reduce_rec(e, c))?;
                if k.kind == CK::Quot { return self.major_step(h, &xs, k.n as usize, 2, 0) }
                let Kind::Rec(rec) = &decl(c).kind else { unreachable!() };
                if rec.k { return self.k_step(h, rec, &xs) }
                if self.cx.made(rec.ind, h) { return Some(self.made_step(h, rec, &xs)) }
                if self.cx.is_proof(xs[rec.major()]) {
                    if rec.ind != known().acc { fail!("hard-proof", "ι of {}", show(c)) }
                    return Some(self.acc_step(h, c, rec, &xs));
                }
                self.major_step(h, &xs, rec.major(), rec.params, rec.indices)
            }
            _ => None,
        }
    }
    fn proj_step(&mut self, e: E) -> Option<(E, Ev)> { if let Proj(..) = self.cx.n(self.cx.head(e)) { self.step(e, false) } else { None } }
    fn nat_ev(&mut self, a: E) -> (E, Ev) {
        if let Some(n) = self.softly(|c| c.nat_val(a)) { return (self.cx.nat(n), Ev::Refl) }
        let (w, ev) = self.whnf_ev(a);
        let App(f, x) = self.cx.n(w) else { return (w, ev) };
        let (y, ev2) = self.nat_ev(x);
        let (u, ev2) = self.along(f, f, Ev::Refl, &[x], &[To::By(y, ev2)]);
        let n = self.softly(|c| c.nat_val(u)).unwrap();
        let n = self.cx.nat(n);
        (n, self.trans(a, ev, w, ev2, n))
    }
    /// The boxed type that e has: its levels and parameters.
    fn box_of(&mut self, e: E) -> Option<(Boxed, Ls, Vec<E>)> {
        if !boxes() { return None }
        let t = self.type_whnf(e);
        let (f, xs) = self.cx.spine(t);
        let Const(c, ls) = self.cx.n(f) else { return None };
        boxed(c).map(|b| (b, ls, xs))
    }
    fn box_call(&mut self, c: Name, ls: Ls, ps: &[E], x: E) -> E { let g = self.cx.mk(Const(c, ls)); let g = self.cx.apps(g, ps); self.cx.app(g, x) }
    /// From the boxed type to the type of its field, or from x to its field.
    fn box_path(&mut self, b: Boxed, ls: Ls, ps: &[E], of: Option<E>) -> (E, A) {
        let f = self.cx.mk(Const(b.ty, ls));
        let w = self.cx.apps(f, ps);
        let a = self.cx.quiet(|k| k.unfold(w, f));
        let ((u, sig), t) = (self.use_sig(b.ty, ls), self.cx.const_type(b.ty, ls));
        let g = self.global(&u, if of.is_some() { "point" } else { "path" });
        let g = self.telescope(g, t, &sig, &sig.coded_takes, ps, true).0;
        let Some(x) = of else { return (a, g) };
        self.has_type(x, w);
        let x = self.val(x);
        (a, self.l.o.app(g, x))
    }
    /// A boxed type goes to the type of its field, and a cast to what it casts.
    fn box_step(&mut self, e: E, h: E, b: Boxed) -> Option<(E, Ev)> {
        let (Const(c, ls), xs) = (self.cx.n(h), self.cx.spine(e).1) else { unreachable!() };
        if xs.len() < b.n + (c != b.ty) as usize { return None }
        let (ps, full) = (&xs[..b.n], self.l.paths.full);
        if c == b.ty { return full.then(|| { let (a, p) = self.box_path(b, ls, ps, None); (a, Ev::Path(p)) }) }
        if c == b.wrap { return full.then(|| (xs[b.n], Ev::Het(self.box_path(b, ls, ps, Some(e)).1))) }
        let (w, ev) = self.whnf_ev(xs[b.n]);
        let still = self.layers(w) >= self.layers(xs[b.n]);
        let other = if still && ev != Ev::Refl { self.box_of(w) } else { None };
        if other.as_ref().is_some_and(|o| o.0.ty == b.ty && self.cx.quiet(|c| c.in_mode(0, |c| ps.iter().zip(&o.2).all(|(&p, &q)| c.deq(p, q))))) { return self.major_step(h, &xs, b.n, b.n, 0) }
        if !full || still && other.is_none() { return None }
        let (x, f) = (xs[b.n], self.cx.apps(h, &xs[..=b.n]));
        let p = Ev::Het(self.box_path(b, ls, ps, Some(x)).1);
        let p = self.sym(p, x, f);
        let (mut p, mut w) = (self.trans(f, p, x, ev, w), w);
        if let Some((k, ls, qs)) = other {
            let (u, q) = (self.box_call(k.unwrap, ls, &qs, w), Ev::Het(self.box_path(k, ls, &qs, Some(w)).1));
            (p, w) = (self.trans(f, p, w, q, u), u)
        }
        Some(self.follow(f, w, p, &xs[b.n + 1..]))
    }
    fn canonical(&mut self, e: E) -> bool { matches!(self.cx.n(e), Lam(..) | Nat(_)) || self.cx.is_ctor_app(e) }
    /// x is the field of a term, at arguments perhaps, and y is stuck too: y is compared with that term.
    fn unfield(&mut self, x: E, y: E) -> Option<Ev> {
        let (h, xs) = self.cx.spine(x);
        let Const(c, ls) = self.cx.n(h) else { return None };
        let b = boxed(c).filter(|b| b.unwrap == c && xs.len() > b.n && self.l.paths.full && !self.canonical(y))?;
        let (f, rest) = (self.cx.apps(h, &xs[..=b.n]), &xs[b.n + 1..]);
        if rest.is_empty() {
            let p = Ev::Het(self.box_path(b, ls, &xs[..b.n], Some(xs[b.n])).1);
            let (p, q) = (self.sym(p, xs[b.n], x), self.eq(xs[b.n], y));
            return Some(self.trans(x, p, xs[b.n], q, y));
        }
        let (g, ys) = self.cx.spine(y);
        let k = ys.len().checked_sub(rest.len())?;
        let g = self.cx.apps(g, &ys[..k]);
        if !self.oracle(|c| c.deq(f, g) && rest.iter().zip(&ys[k..]).all(|(&a, &b)| c.deq(a, b))) { return None }
        let (ev, to) = (self.eq(f, g), ys[k..].iter().map(|&y| To::At(y)).collect::<Vec<To>>());
        let (z, ev) = self.along(f, g, ev, rest, &to);
        self.one_type(z, y);
        Some(ev)
    }
    fn layers(&mut self, e: E) -> u32 {
        let (mut t, mut n) = (self.type_whnf(e), 0);
        while self.cx.head_const(t).is_some_and(|c| boxed(c).is_some()) { let h = self.cx.head(t); t = self.cx.quiet(|k| { let u = k.unfold(t, h); k.in_mode(SOFT, |k| k.whnf(u)) }); n += 1 }
        n
    }
    /// x lies in more boxes than y: the field of x.
    fn unbox_step(&mut self, x: E, y: E) -> Option<(E, Ev)> {
        if !self.l.paths.full || !self.canonical(y) || self.layers(x) <= self.layers(y) { return None }
        let (b, ls, ps) = self.box_of(x)?;
        Some((self.box_call(b.unwrap, ls, &ps, x), Ev::Het(self.box_path(b, ls, &ps, Some(x)).1)))
    }
    /// In a readable proof, a definition that casts goes by Mathlib's lemma on it where Lean takes K.
    fn idle_cast(&mut self, e: E, h: E) -> Option<(E, Ev)> {
        const LEMMAS: &str = "CategoryTheory.eqToHom_refl CategoryTheory.eqToIso_refl cast_eq SimpleGraph.Walk.copy_rfl_rfl Equiv.cast_refl Quiver.homOfEq_rfl Quiver.Path.cast_rfl_rfl \
            Quiver.Hom.cast_rfl_rfl uniqueElim_default Function.update_self Pi.single_eq_same Pi.mulSingle_eq_same Fin.snoc_last Fin.insertNth_apply_same SSet.S.cast_eq_self \
            Equiv.piCongrLeft_refl Equiv.piCongrLeft'_refl HomologicalComplex.XIsoOfEq_rfl";
        static BY: std::sync::LazyLock<Map<Name, Name>> = std::sync::LazyLock::new(|| {
            let mut cx = Cx::default();
            LEMMAS.split_whitespace().filter_map(find).filter_map(|t| { let mut r = cx.import(decl(t).ty, &[], &[]); while let Pi(_, b) = cx.n(r) { r = b } Some((cx.head_const(*cx.spine(r).1.get(1)?)?, t)) }).collect()
        });
        let Const(c, ls) = self.cx.n(h) else { return None };
        let &thm = BY.get(&c).filter(|_| self.l.dec.on)?;
        let m = self.cx.mark();
        self.cx.in_mode(0, |c| c.whnf(e));
        let t = self.cx.take(m);
        if self.cx.hard_kinds(t) & 1 == 0 || !self.earlier(thm) || self.site(e, "idle").is_none() { return None }
        // the lemma's levels and variables, read off its left side
        let own = self.cx.generic(thm);
        let (mut t, mut n) = (self.cx.const_type(thm, own), 0);
        while let Pi(_, b) = self.cx.n(t) { t = b; n += 1 }
        let (f, ps) = self.cx.spine(self.cx.spine(t).1[1]);
        let (Const(_, us), xs) = (self.cx.n(f), self.cx.spine(e).1) else { return None };
        let (us, given) = (self.cx.ls(us), self.cx.ls(ls));
        let level = |c: &Cx, u: Name| us.iter().zip(&given).find_map(|(&a, &b)| match (c.ln(a), c.ln(b)) { (LN::Param(p), _) if p == u => Some(b), (LN::Succ(a), LN::Succ(b)) if c.ln(a) == LN::Param(u) => Some(b), _ => None });
        let levels: Vec<L> = decl(thm).levels.iter().map(|&u| level(&self.cx, u)).collect::<Option<_>>()?;
        let ys: Vec<E> = (0..n).map(|i| ps.iter().position(|&p| self.cx.n(p) == Var(n - 1 - i)).and_then(|k| xs.get(k).copied())).collect::<Option<_>>()?;
        if xs.len() < ps.len() { return None }
        let (proof, path) = (self.cx.call(show(thm), &levels, &ys), self.sh(crate::sig::Shape::Path));
        let p = self.cx.infer(proof);
        let (sides, head) = (self.cx.spine(p).1, self.cx.apps(h, &xs[..ps.len()]));
        let mut out = None;
        self.or_none(200_000, |tr| {
            if !tr.easy(head, sides[1]) { return None }
            let a = tr.check(proof, p, path);
            tr.l.paths.laws.insert(a);
            let r = tr.follow(sides[1], sides[2], Ev::Path(a), &xs[ps.len()..]);
            out = Some(r);
            Some(r.1)
        })?;
        out
    }
    fn delta_ev(&mut self, e: E, h: E, k: CI) -> Option<(E, Ev)> {
        if let Some(r) = self.idle_cast(e, h) { return Some(r) }
        if let Some(u) = self.softly(|c| c.delta(e, h, k)) { return Some((u, Ev::Refl)) }
        self.oracle(|c| c.delta(e, h, k))?;
        if let Some(b) = self.cx.head_const(h).and_then(boxed) { return self.box_step(e, h, b) }
        if k.kind == CK::Law { return Some(self.law_step(e, h)) }
        let xs = self.cx.spine(e).1;
        let o = self.untwinned(h);
        if o != h && (xs.len() != 2 || self.oracle(|c| c.nat_op(e, k.op)).is_none()) {
            let ev = self.eq(h, o);
            return Some(self.follow(h, o, ev, &xs));
        }
        if xs.len() != 2 { fail!("hard-proof", "the body of {}", self.cx.show(h, 1)) }
        if let Some(r) = self.oracle(|c| c.nat_op(e, k.op)) {
            let (a, b) = (self.nat_ev(xs[0]), self.nat_ev(xs[1]));
            let (u, ev) = self.along(h, h, Ev::Refl, &xs, &[To::By(a.0, a.1), To::By(b.0, b.1)]);
            let u = if ev == Ev::Refl { self.cx.apps(h, &[a.0, b.0]) } else { u };
            if self.softly(|c| c.delta(u, h, k)).is_some() { return Some((r, ev)) }
            let lemma = self.lemma(h, "native");
            let (x, y) = (self.val(a.0), self.val(b.0));
            let p = Ev::Path(self.l.o.call(&lemma, "", &[x, y]));
            return Some((r, self.trans(e, ev, u, p, r)));
        }
        let (a, b) = (if native(k.op) { (xs[0], Ev::Refl) } else { self.whnf_ev(xs[0]) }, self.whnf_ev(xs[1]));
        if native(k.op) && b.1 == Ev::Refl { return Some(self.clause(e, h, k, &xs)) }
        if a.1 == Ev::Refl && b.1 == Ev::Refl { fail!("hard-proof", "the body of {}", self.cx.show(h, 1)) }
        Some(self.along(h, h, Ev::Refl, &xs, &[To::By(a.0, a.1), To::By(b.0, b.1)]))
    }
    /// A clause of Lean's for a native operation.
    fn clause(&mut self, e: E, h: E, k: CI, xs: &[E]) -> (E, Ev) {
        let r = self.oracle(|c| c.nat_rule(e, h, k.op)).unwrap();
        let (part, ys) = match self.softly(|c| c.nat_shape(xs[1])) {
            Some((NO, _)) => ("at_zero", vec![xs[0]]),
            Some((q, _)) => ("at_suc", vec![xs[0], q]),
            None => fail!("hard-proof", "no clause of {}", self.cx.show(h, 1)),
        };
        let (lemma, ys): (_, Vec<A>) = (self.lemma(h, part), ys.into_iter().map(|y| self.val(y)).collect());
        let p = self.l.o.call(&lemma, "", &ys);
        self.l.paths.laws.insert(p);
        (r, Ev::Path(p))
    }
    /// The sides of a law at ys, and the path between them.
    fn law_path(&mut self, thm: Name, ys: &[E]) -> (E, E, Ev) {
        let ((l, r), h, path) = (self.cx.sides(thm, ys), self.cx.call(show(thm), &[], ys), self.sh(crate::sig::Shape::Path));
        let p = self.cx.infer(h);
        let a = self.check(h, p, path);
        self.l.paths.laws.insert(a);
        (l, r, Ev::Path(a))
    }
    /// In a readable proof, simp with the laws that the path from a to b goes along, if these name nothing that it binds.
    fn by_laws(&mut self, path: A, a: E, b: E) -> Option<A> {
        if !self.l.dec.on { return None }
        let (mut todo, mut seen, mut laws, mut bound) = (vec![path], Set::default(), vec![], Set::default());
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            if self.l.paths.laws.contains(&x) { laws.push((x, false)); continue }
            let n = self.l.o.n(x);
            if let Some(v) = self.l.o.parts(n, |y| todo.push(y)).filter(|_| !matches!(n, AN::Var(_))) { bound.insert(v); }
        }
        todo.extend(laws.iter().map(|l| l.0));
        seen.clear();
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            let n = self.l.o.n(x);
            if self.l.o.parts(n, |y| todo.push(y)).is_some_and(|v| matches!(n, AN::Var(_)) && bound.contains(&v)) { return None }
        }
        if laws.is_empty() { return None }
        laws.reverse();
        let both = self.cx.app(a, b);
        let k = self.site(both, "step")?;
        let last = self.l.paths.opens.map(|_| { let x = self.l.o.global("refl", ""); self.l.o.mk(AN::Unfold(INT, x)) });
        self.l.paths.opens = last.map(|_| true);
        let r = self.tactic("simp", &laws, last, false);
        Some(self.mark(k, r))
    }
    fn law_step(&mut self, e: E, h: E) -> (E, Ev) {
        let law = env().laws[&self.cx.head_const(h).unwrap()];
        let (mut cur, mut ev, mut xs) = (e, Ev::Refl, self.cx.spine(e).1);
        for (thm, at) in env().cases.get(&self.cx.head_const(h).unwrap()).into_iter().flatten() {
            if !at.iter().all(|&(p, k)| self.oracle(|c| { let w = c.whnf(xs[p]); c.head_const(w) == Some(k) })) { continue }
            let (mut to, mut ys, mut moves) = (vec![To::Follow; xs.len()], vec![], false);
            for p in 0..law.args {
                if !at.iter().any(|a| a.0 == p) { ys.push(xs[p]); continue }
                let (w, k) = self.whnf_ev(xs[p]);
                (to[p], moves) = (To::By(w, k), moves || k != Ev::Refl);
                ys.extend(self.cx.spine(w).1);
            }
            if moves { (cur, ev) = self.along(h, h, Ev::Refl, &xs, &to) }
            let (l, r, k) = self.law_path(*thm, &ys);
            let (u, k) = self.follow(l, r, k, &xs[law.args..]);
            return (u, self.trans(e, ev, cur, k, u));
        }
        let mut ys = xs[..law.args].to_vec();
        if let Some((p, _)) = law.major {
            let (w, k) = self.whnf_ev(xs[p]);
            if k != Ev::Refl {
                let mut to = vec![To::Follow; xs.len()];
                to[p] = To::By(w, k);
                (cur, ev) = self.along(h, h, Ev::Refl, &xs, &to);
                xs = self.cx.spine(cur).1;
            }
            ys = [&xs[..p], &self.cx.spine(w).1, &xs[p + 1..law.args]].concat();
        }
        let (l, r, k) = self.law_path(law.thm, &ys);
        let (u, k) = self.follow(l, r, k, &xs[law.args..]);
        (u, self.trans(e, ev, cur, k, u))
    }
    /// e as the constructor that makes other at its fields, by the law of η.
    fn view_step(&mut self, e: E, other: E) -> Option<(E, Ev)> {
        let mk = self.cx.head_const(other)?;
        let eta = *env().views.get(&mk).filter(|_| self.cx.head_const(e) != Some(mk))?;
        let (l, _, ev) = self.law_path(eta, &[e]);
        Some((l, self.sym(ev, l, e)))
    }
    pub fn whnf_ev(&mut self, e: E) -> (E, Ev) {
        if let Some(&(w, ev, t)) = self.l.paths.whnf.get(&(e, self.l.paths.full)) { self.cx.push(t); return (w, ev) }
        self.deeper(e, e);
        let m = self.cx.mark();
        let (mut cur, mut acc) = (e, Ev::Refl);
        let w = loop {
            let mut w = cur;
            // in a readable proof step by step, so that idle_cast sees each call
            while self.l.dec.on {
                w = self.softly(|c| c.whc(w, false));
                let Some((h, k)) = self.cx.height(w) else { break };
                let m = self.cx.mark();
                if self.idle_cast(w, h).is_some() { self.cx.drop_to(m); break }
                match self.softly(|c| c.delta(w, h, k)) { Some(u) => w = u, None => break }
            }
            if !self.l.dec.on { w = self.softly(|c| c.whnf(cur)) }
            let next = match self.cx.height(w) { Some((h, k)) => self.delta_ev(w, h, k), None => self.step(w, false) };
            let Some((u, ev)) = next else { break w };
            self.one_type(w, cur);
            let to = self.to_operation(cur, w);
            let ev = self.trans(cur, to, w, ev, u);
            acc = self.trans(e, acc, cur, ev, u);
            cur = u;
            self.cx.squash(m);
        };
        if acc != Ev::Refl { self.one_type(w, cur) }
        let t = self.cx.squash(m);
        self.l.paths.depth -= 1;
        self.l.paths.whnf.insert((e, self.l.paths.full), (w, acc, t));
        (w, acc)
    }

    // Conversion
    /// Lean finds the data t and s equal.
    pub fn eq(&mut self, t: E, s: E) -> Ev {
        if t == s { return Ev::Refl }
        if let Some(&(ev, tr)) = self.l.paths.eq.get(&(t, s)) { self.cx.push(tr); return ev }
        self.deeper(t, s);
        let m = self.cx.mark();
        let (a, b) = (self.cx.infer(t), self.cx.infer(s));
        let ev = if self.imaged(t, s) { self.parallel(t, s) } else if self.imaged(s, t) { let ev = self.eq(s, t); self.sym(ev, s, t) }
            else if self.cx.bears(a, b) && self.easy(t, s) { Ev::Refl } else { self.cx.drop_to(m); self.hard_eq(t, s) };
        let tr = self.cx.squash(m);
        self.l.paths.depth -= 1;
        self.l.paths.eq.insert((t, s), (ev, tr));
        ev
    }
    /// The soft path t from a to b unfolds a definition that computes on ℕ, and a large numeral is at hand.
    pub fn counts(&mut self, t: T, a: E, b: E) -> bool {
        t != 0 && (self.wide(a) || self.wide(b)) && self.cx.needs(t).unfold.iter().any(|&c| self.cx.head_const(c).is_some_and(|c| env().twin.contains_key(&c)))
    }
    /// It has a numeral that is too large for antt to count down from.
    pub fn wide(&mut self, e: E) -> bool {
        if env().twin.is_empty() { return false }
        match self.cx.n(e) {
            Nat(i) => self.cx.nats[i as usize].approx() > 20_000.0,
            n @ (App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) => {
                if let Some(&r) = self.l.paths.wide.get(&e) { return r }
                let mut r = false;
                n.map(|x, _| { r = r || self.wide(x); x });
                self.l.paths.wide.insert(e, r);
                r
            }
            _ => false,
        }
    }
    /// Two boxes over one type, or two terms with one field.
    fn through(&mut self, t: E, s: E) -> Option<Ev> {
        if !boxes() { return None }
        let m = self.cx.mark();
        let types = [t, s].map(|e| { let w = self.softly(|c| c.whnf(e)); let (f, xs) = self.cx.spine(w); match self.cx.n(f) { Const(c, ls) => boxed(c).filter(|b| b.ty == c && b.n == xs.len()).map(|b| (b, ls, xs)), _ => None } });
        let (of, [Some(x), Some(y)]) = (match types { [Some(_), Some(_)] => (false, types), _ => (true, [self.box_of(t), self.box_of(s)]) }) else { self.cx.drop_to(m); return None };
        let [a, b] = [&x, &y].map(|z| { let f = self.cx.mk(Const(z.0.ty, z.1)); let w = self.cx.apps(f, &z.2); self.cx.quiet(|k| k.unfold(w, f)) });
        let (u, v) = (self.box_call(x.0.unwrap, x.1, &x.2, t), self.box_call(y.0.unwrap, y.1, &y.2, s));
        let soft = |tr: &mut Tr, a: E, b: E| tr.cx.bounded(100_000, |c| c.in_mode(SOFT, |c| c.deq(a, b))) == Some(true);
        // the fields are compared as they compute: one type of fields says nothing of the parameters
        let same = soft(self, a, b) && (!of || { let (u, v) = (self.softly(|c| c.whnf(u)), self.softly(|c| c.whnf(v))); !(self.cx.head_const(u) == Some(x.0.unwrap) && self.cx.head_const(v) == Some(y.0.unwrap)) && soft(self, u, v) });
        if !same { self.cx.drop_to(m); return None }
        let (p, q) = (self.box_path(x.0, x.1, &x.2, of.then_some(t)).1, self.box_path(y.0, y.1, &y.2, of.then_some(s)).1);
        let (p, q, u, v) = if of { (Ev::Het(p), Ev::Het(q), u, v) } else { (Ev::Path(p), Ev::Path(q), a, b) };
        let q = self.sym(q, s, v);
        Some(self.trans(t, p, u, q, s))
    }
    fn hard_eq(&mut self, t: E, s: E) -> Ev {
        if let Some(ev) = self.through(t, s) { return ev }
        let mut numbers = None;
        if let Some(ev) = self.or_none(50_000_000, |tr| tr.by_twins(t, s, &mut numbers)) { return ev }
        if let Some(k) = numbers.and_then(|k| self.cx.bearable(k)) {
            let (a, b) = (self.cx.infer(t), self.cx.infer(s));
            if self.cx.bears(a, b) { self.cx.push(k); return Ev::Refl }
        }
        self.walk(t, s)
    }
    fn untwinned(&mut self, e: E) -> E {
        if env().twin.is_empty() { return e }
        if let Const(k, ls) = self.cx.n(e) { return match env().twinned.get(&k) { Some(&o) if ci(k).kind == CK::Def => self.cx.mk(Const(o, ls)), _ => e } }
        if let Some(&r) = self.l.paths.untwin.get(&e) { return r }
        let n = self.cx.n(e).map(|x, _| self.untwinned(x));
        let r = self.cx.remk(e, n);
        self.l.paths.untwin.insert(e, r);
        r
    }
    fn imaged(&mut self, t: E, s: E) -> bool { let u = self.untwinned(s); u != s && (u == t || self.cx.twin_image(t, s)) }
    /// From c to its twin.
    fn twin_path(&mut self, c: E, twin: E) -> Ev {
        let Const(k, ls) = self.cx.n(c) else { unreachable!() };
        let name = env().twin[&k].1;
        if crate::level::item_mask(self.l.item).0 == name {
            let (u, v) = (self.cx.unfold(c, c), self.cx.unfold(twin, twin));
            if self.imaged(u, v) { return self.eq(u, v) }
            let w = self.untwinned(v);
            let (p, q) = (self.eq(u, w), self.eq(w, v));
            return self.trans(u, p, w, q, v);
        }
        let (h, path) = (self.cx.mk(Const(name, ls)), self.sh(crate::sig::Shape::Path));
        let p = self.cx.infer(h);
        Ev::Path(self.check(h, p, path))
    }
    /// t is s with each twin's original for it: a congruence at each node, and nothing is computed.
    fn parallel(&mut self, t: E, s: E) -> Ev {
        // an open head against its function over twins: the ends are written, so that antt meets t's own text
        let (mut f, mut g, mut xs, mut ys) = (t, s, vec![], vec![]);
        loop {
            if self.cx.k.twins.heads.contains(&(f, g)) && self.untwinned(g) != f {
                if f != t { let ev = self.eq(f, g); xs.reverse(); ys.reverse(); let (b, ev) = self.along(f, g, ev, &xs, &ys); self.one_type(b, s); return ev }
                let ev = if let Some(&u) = self.cx.k.twins.names.get(&t) {
                    let tr = self.cx.unfold_trace(self.cx.head(t));
                    self.cx.push(tr);
                    self.eq(u, s)
                } else {
                    let w = self.untwinned(s);
                    let (p, ev) = (self.eq(t, w), self.eq(w, s));
                    self.trans(t, p, w, ev, s)
                };
                let ev = self.sym(ev, t, s);
                return self.sym(ev, s, t);
            }
            let (App(a, x), App(b, y)) = (self.cx.n(f), self.cx.n(g)) else { break };
            xs.push(x); ys.push(To::At(y)); (f, g) = (a, b)
        }
        match (self.cx.n(t), self.cx.n(s)) {
            (Const(..), _) => self.twin_path(t, s),
            (Lam(..), _) => self.lam_congr(t, s),
            (Pi(..), _) => { let mut mo = self.motion(&[t, s]); let p = self.moving_pi(&mut mo, t, s); self.finish(&mo, p).2 }
            (Let(..), _) => { let (a, b) = (self.cx.zeta(t), self.cx.zeta(s)); self.eq(a, b) }
            (Proj(c, i, x), Proj(_, _, y)) => if self.cx.is_proof(x) { Ev::Refl } else { let ev = self.eq(x, y); self.proj_line(c, i, x, y, ev).1 },
            _ => if matches!(self.cx.n(self.cx.head(t)), Lam(..) | Let(..)) {
                let [a, b] = [t, s].map(|e| { let (f, xs) = self.cx.spine(e); let f = self.cx.zeta(f); self.cx.beta(f, &xs) });
                self.eq(a, b)
            } else { self.congr(t, s) },
        }
    }
    /// Closed values that Lean finds equal by computing on large numbers: their twins are equal by soft steps.
    fn by_twins(&mut self, t: E, s: E, numbers: &mut Option<T>) -> Option<Ev> {
        if env().twin.is_empty() { return None }
        let plain = |c: &Cx, e: E| { let (f, xs) = c.spine(e); matches!(c.n(f), Nat(_)) || c.head_const(f).is_some_and(|k| ci(k).op != Op::None) && xs.len() == 2 && xs.iter().all(|&x| matches!(c.n(x), Nat(_))) };
        if plain(&self.cx, t) && plain(&self.cx, s) { return None }
        let ty = self.type_whnf(t);
        if !matches!(self.cx.n(self.cx.head(ty)), Const(..)) { return None }
        let m = self.cx.mark();
        self.cx.in_mode(0, |c| c.deq(t, s));
        let k = self.cx.take(m);
        if self.cx.hard_kinds(k) != 1 << Hard::BigNat as u8 { return None }
        *numbers = Some(k);
        if crate::table::on() { if let Some(ev) = self.or_none(20_000_000, |tr| tr.by_instance(t, s)) { return Some(ev) } }
        let (x, y) = (self.cx.twin_term(t, k), self.cx.twin_term(s, k));
        let (u, v) = (self.cx.infer(x), self.cx.infer(y));
        if !(self.cx.twin_image(t, x) && self.cx.twin_image(s, y)) && self.cx.bearable(k).is_some() { return None }
        if (self.untwinned(x), self.untwinned(y)) == (x, y) { return None }
        let [a, b] = [(t, x), (s, y)].map(|(t, x)| if self.cx.twin_image(t, x) { t } else { self.untwinned(x) });
        if !(self.easy(u, v) && self.easy(x, y) && self.easy(t, a) && self.easy(s, b)) { self.cx.drop_to(m); return None }
        self.one_type(t, a); self.one_type(s, b);
        let [p, q] = [(t, a, x), (s, b, y)].map(|(t, a, x)| { let (p, q) = (self.at_variables(t, a), self.eq(a, x)); self.trans(t, p, a, q, x) });
        let q = self.sym(q, s, y);
        Some(self.trans(t, p, x, q, s))
    }
    /// As by_twins, where t has an instance with a twin. The twin takes its place in types too, so t must be a term for any such instance.
    fn by_instance(&mut self, t: E, s: E) -> Option<Ev> {
        fn go(c: &mut Cx, e: E, from: E, to: E, seen: &mut Map<E, E>) -> E {
            if e == from { return to }
            if let Some(&r) = seen.get(&e) { return r }
            let n = c.n(e).map(|x, _| go(c, x, from, to, seen));
            let r = c.remk(e, n);
            seen.insert(e, r);
            r
        }
        let c = find(TWINNED_INSTANCE)?;
        let twin = env().twin.get(&c)?.0;
        let (a, b) = (self.cx.konst(c, &[]), self.cx.konst(twin, &[]));
        let (d, ty, l) = (self.cx.infer(a), self.cx.infer(t), self.cx.above(&[t, s]));
        let y = self.cx.local(l, d, DATA);
        let u = go(&mut self.cx, t, a, y, &mut Map::default());
        if u == t { return None }
        let m = self.cx.mark();
        self.cx.check_against(u, ty);
        let k = self.cx.take(m);
        let (f, x) = (self.cx.bind(Lam, &[y], u), self.cx.subst(u, &[y], &[b]));
        if self.cx.is_hard(k) || !self.easy(x, s) { return None }
        let ev = self.twin_path(a, b);
        Some(self.along(f, f, Ev::Refl, &[a], &[To::By(b, ev)]).1)
    }
    /// t and s are equal by soft steps. antt may compute an operation that it meets under an instance, so where they are equal
    /// with x + 2 for each large numeral, the path is rfl there.
    fn at_variables(&mut self, t: E, s: E) -> Ev {
        fn go(c: &mut Cx, e: E, base: u32, ns: &mut Vec<(E, E)>, seen: &mut Map<E, E>) -> E {
            if let Some(&r) = seen.get(&e) { return r }
            let r = match c.n(e) {
                Nat(i) if c.nats[i as usize].approx() > 255.0 => {
                    let (t, s, n) = (c.infer(e), c.konst(known().succ, &[]), c.nats[i as usize].sub(&crate::big::Big::of(2)));
                    let (x, n) = (c.local(base + ns.len() as u32, t, DATA), c.nat(n));
                    ns.push((n, x));
                    let x = c.app(s, x);
                    c.app(s, x)
                }
                n => { let n = n.map(|x, _| go(c, x, base, ns, seen)); c.remk(e, n) }
            };
            seen.insert(e, r);
            r
        }
        if t == s { return Ev::Refl }
        let (base, mut ns, mut seen) = (self.cx.above(&[t, s]), vec![], Map::default());
        let (u, v) = (go(&mut self.cx, t, base, &mut ns, &mut seen), go(&mut self.cx, s, base, &mut ns, &mut seen));
        if ns.is_empty() { return Ev::Refl }
        let (lits, xs): (Vec<E>, Vec<E>) = ns.into_iter().unzip();
        let (f, g) = (self.cx.bind(Lam, &xs, u), self.cx.bind(Lam, &xs, v));
        self.or_none(300_000, |tr| {
            let (a, b) = (tr.cx.infer(u), tr.cx.infer(v));
            if tr.cx.bounded(100_000, |c| c.in_mode(SOFT, |c| c.deq(a, b) && c.deq(u, v))) != Some(true) { return None }
            let ty = tr.cx.infer(f);
            let (l, xs) = (tr.alev(ty), [tr.ty(ty), tr.val(f), tr.val(g), tr.as_path(Ev::Refl, f, f)]);
            let p = Ev::Path(tr.l.o.call("P-same", &l, &xs));
            Some(tr.follow(f, g, p, &lits).1)
        }).unwrap_or(Ev::Refl)
    }
    /// f, or None and no trace if it fails or takes more than so many steps.
    fn or_none(&mut self, steps: u64, f: impl FnOnce(&mut Tr) -> Option<Ev>) -> Option<Ev> {
        let (m, depth, mode, limit) = (self.cx.mark(), self.l.paths.depth, self.cx.k.mode, self.cx.k.limit);
        let mine = self.cx.k.steps + steps;
        let own = limit == 0 || mine < limit;
        if own { self.cx.k.limit = mine }
        let r = attempt(|| f(self));
        self.cx.k.limit = limit;
        match r {
            Ok(Some(ev)) => Some(ev),
            Err(f) if f.kind == "steps" && !(own && f.msg.is_empty()) || f.kind == "deep" => std::panic::resume_unwind(Box::new(f)),
            r => { if let (Err(f), true) = (&r, logs("paths")) { eprintln!("none: {} {}", f.kind, f.msg) } self.cx.drop_to(m); (self.l.paths.depth, self.cx.k.mode, self.l.in_proof) = (depth, mode, true); None }
        }
    }
    /// e unfolds to w.
    fn to_operation(&mut self, e: E, w: E) -> Ev {
        if e != w && self.cx.head_const(w).is_some_and(|c| ci(c).op != Op::None) && self.wide(w) { self.at_variables(e, w) } else { Ev::Refl }
    }
    fn walk(&mut self, t0: E, s0: E) -> Ev {
        let m = self.cx.mark();
        let full = boxes() && { self.cx.defeq(t0, s0); let k = self.cx.take(m); let (a, b) = (self.cx.infer(t0), self.cx.infer(s0)); self.cx.unboxes(k) || { self.cx.defeq(a, b); let k = self.cx.take(m); self.cx.unboxes(k) } };
        let was = std::mem::replace(&mut self.l.paths.full, full);
        let (t, s, ev) = self.walk_on(t0, s0);
        self.l.paths.full = was;
        self.one_type(t0, t); self.one_type(s0, s);
        let (p, q) = (self.to_operation(t0, t), self.to_operation(s0, s));
        let (ev, q) = (self.trans(t0, p, t, ev, s), self.sym(q, s0, s));
        self.trans(t0, ev, s, q, s0)
    }
    fn left(&mut self, t: E, (u, ev): (E, Ev), s: E) -> (E, E, Ev) { let r = self.eq(u, s); (t, s, self.trans(t, ev, u, r, s)) }
    fn right(&mut self, t: E, (u, ev): (E, Ev), s: E) -> (E, E, Ev) { let r = self.eq(t, u); let ev = self.sym(ev, s, u); (t, s, self.trans(t, r, u, ev, s)) }
    fn args_eq(&mut self, t: E, s: E, sure: bool) -> bool {
        if sure { self.oracle(|c| c.eq_args(t, s)) } else { self.oracle(|c| c.bounded(20_000, |c| c.eq_args(t, s))) == Some(true) }
    }
    fn stalls(&mut self, e: E, h: E, k: CI) -> bool {
        let Const(c, _) = self.cx.n(h) else { return false };
        if !crate::clauses::done(c) { return false }
        let Some(w) = self.oracle(|x| {
            let mut u = x.delta(e, h, k)?;
            loop {
                u = x.whc(u, false);
                match x.height(u) { Some((g, k)) if k.marked && k.op == Op::None => u = x.delta(u, g, k)?, _ => return Some(u) }
            }
        }) else { return false };
        match self.cx.n(self.cx.head(w)) { Proj(..) => true, Const(d, _) => ci(d).kind == CK::Rec, _ => false }
    }
    /// The terms that t and s have become by soft steps, and why these are equal.
    fn walk_on(&mut self, mut t: E, mut s: E) -> (E, E, Ev) {
        let m = self.cx.mark();
        let (mut cheap, mut patient) = (true, true);
        loop {
            self.cx.squash(m);
            (t, s) = (self.softly(|c| c.whc(t, cheap)), self.softly(|c| c.whc(s, cheap)));
            if t == s { return (t, s, Ev::Refl) }
            match (self.cx.n(t), self.cx.n(s)) {
                (Lam(..), Lam(..)) => return (t, s, self.lam_congr(t, s)),
                (Pi(..), Pi(..)) => { let mut mo = self.motion(&[t, s]); let p = self.moving_pi(&mut mo, t, s); return (t, s, self.finish(&mo, p).2) }
                _ => {}
            }
            if let Some(r) = self.step(t, cheap) { return self.left(t, r, s) }
            if let Some(r) = self.step(s, cheap) { return self.right(t, r, s) }
            for (x, y, l) in [(t, s, true), (s, t, false)] {
                if self.cx.is_true(y) && (self.cx.level(x) == 0 || self.cx.k.eager) {
                    let (w, ev) = self.whnf_ev(x);
                    if w == y { return (t, s, if l { ev } else { self.sym(ev, x, w) }) }
                }
            }
            let kn = known();
            let succ = |c: &mut Cx, e: E| match c.n(e) {
                App(f, _) if matches!(c.n(f), Const(k, _) if k == kn.succ) => Some(e),
                Nat(i) => c.nats[i as usize].pred().map(|p| { let (f, p) = (c.konst(kn.succ, &[]), c.nat(p)); c.app(f, p) }),
                _ => None,
            };
            if let (Some(a), Some(b)) = (succ(&mut self.cx, t), succ(&mut self.cx, s)) { return (a, b, self.congr(a, b)) }
            if let Some((a, b)) = self.cx.meet(t, s).filter(|&(a, b)| self.args_eq(a, b, true)) { return (a, b, self.congr(a, b)) }
            for (x, y, left) in [(t, s, true), (s, t, false)] {
                if self.cx.eta_box(x, y).is_none() { continue }
                let Some((b, ls, ps)) = self.box_of(y).filter(|b| self.cx.head_const(x) == Some(b.0.wrap)) else { continue };
                let y = self.box_call(b.unwrap, ls, &ps, y);
                let y = self.box_call(b.wrap, ls, &ps, y);
                if !self.args_eq(x, y, true) { continue }
                return if left { (x, y, self.congr(x, y)) } else { (y, x, self.congr(y, x)) };
            }
            let (mut l, mut r) = (self.cx.height(t), self.cx.height(s));
            let ((f, n), (g, n2)) = (self.cx.head_n(t), self.cx.head_n(s));
            if let (Const(c, x), Const(d, y)) = (self.cx.n(f), self.cx.n(g)) {
                let twins = env().twinned.get(&c) == Some(&d) || env().twinned.get(&d) == Some(&c);
                if twins && n == n2 && x == y && self.args_eq(t, s, true) { return (t, s, self.congr(t, s)) }
                if c == d && n == n2 && self.cx.levels_eq(x, y) && self.args_eq(t, s, l.is_none_or(|k| k.1.n != u32::MAX && k.1.op == Op::None)) { return (t, s, self.congr(t, s)) }
            }
            if self.cx.level(t) == 0 && self.cx.level(s) == 0 || self.cx.k.eager {
                if let Some((h, k)) = l.filter(|_| self.oracle(|c| c.reduce_nat(t)).is_some()) { let r = self.delta_ev(t, h, k).unwrap(); return self.left(t, r, s) }
                if let Some((h, k)) = r.filter(|_| self.oracle(|c| c.reduce_nat(s)).is_some()) { let r = self.delta_ev(s, h, k).unwrap(); return self.right(t, r, s) }
            }
            // a call of a function by clauses that takes no step waits for the other side
            let mut held = false;
            if patient { for (e, k) in [(t, &mut l), (s, &mut r)] { if k.is_some_and(|(h, k)| self.stalls(e, h, k)) { *k = None; held = true } } }
            let mut moved = false;
            while !moved && (l.is_some() || r.is_some()) {
                let (mut a, mut b) = (l, r);
                match (l, r) {
                    (Some(_), None) => if let Some(r) = self.proj_step(s) { if r.1 != Ev::Refl { return self.right(t, r, s) } s = r.0; moved = true; break },
                    (None, Some(_)) => if let Some(r) = self.proj_step(t) { if r.1 != Ev::Refl { return self.left(t, r, s) } t = r.0; moved = true; break },
                    (Some((_, x)), Some((_, y))) => if x.n > y.n { b = None } else if x.n < y.n { a = None },
                    _ => {}
                }
                if let Some((h, k)) = a { match self.delta_ev(t, h, k) { Some((u, Ev::Refl)) => { t = u; moved = true } Some(r) => return self.left(t, r, s), None => l = None } }
                if let Some((h, k)) = b { match self.delta_ev(s, h, k) { Some((u, Ev::Refl)) => { s = u; moved = true } Some(r) => return self.right(t, r, s), None => r = None } }
            }
            if moved { cheap = true; continue }
            if held { if cheap { cheap = false } else { patient = false } continue }
            if let (Proj(c, i, x), Proj(_, j, y)) = (self.cx.n(f), self.cx.n(g)) {
                if i == j && n == n2 {
                    // two calls of a function that is given by clauses
                    if let (Some(a), Some(b)) = (crate::clauses::fold(self, t), crate::clauses::fold(self, s)) { if self.cx.head(a) == self.cx.head(b) && self.args_eq(a, b, true) { return (t, s, self.congr(a, b)) } }
                    if n == 0 && self.oracle(|c| c.deq(x, y)) { let ev = self.eq(x, y); let (b, ev) = self.proj_line(c, i, x, y, ev); return (t, b, ev) }
                    if n > 0 && self.oracle(|c| c.deq(f, g)) && self.args_eq(t, s, true) { return (t, s, self.congr(t, s)) }
                }
            }
            if cheap { cheap = false; continue }
            if n > 0 && n == n2 && !matches!(self.cx.n(f), Proj(..) | Const(..)) && self.oracle(|c| c.deq(f, g)) && self.args_eq(t, s, true) { return (t, s, self.congr(t, s)) }
            if let Some(ev) = self.unfield(t, s) { return (t, s, ev) }
            if let Some(ev) = self.unfield(s, t) { return (t, s, self.sym(ev, s, t)) }
            if let Some(r) = self.unbox_step(t, s) { return self.left(t, r, s) }
            if let Some(r) = self.unbox_step(s, t) { return self.right(t, r, s) }
            if let Lam(..) = self.cx.n(t) { s = self.eta_soft(s); continue }
            if let Lam(..) = self.cx.n(s) { t = self.eta_soft(t); continue }
            if let Str(i) = self.cx.n(t) { t = self.cx.str_ctor(i); cheap = true; continue }
            if let Str(i) = self.cx.n(s) { s = self.cx.str_ctor(i); cheap = true; continue }
            if let Some(r) = self.quot_body(t, s) { return self.left(t, r, s) }
            if let Some(r) = self.quot_body(s, t) { return self.right(t, r, s) }
            if let Some(r) = self.view_step(t, s) { return self.left(t, r, s) }
            if let Some(r) = self.view_step(s, t) { return self.right(t, r, s) }
            if self.cx.is_ctor_app(s) { if let Some(r) = self.eta_step(t) { return self.left(t, r, s) } }
            if self.cx.is_ctor_app(t) { if let Some(r) = self.eta_step(s) { return self.right(t, r, s) } }
            let (a, b) = (self.eta_fields(t), self.eta_fields(s));
            if let (Some(a), Some(b), true) = (a, b, (a, b) != (Some(t), Some(s))) { return (a, b, self.congr(a, b)) }
            if let (true, Some((k, ls, ps)), Some((k2, ls2, qs))) = (self.l.paths.full, self.box_of(t), self.box_of(s)) {
                let (u, v) = (self.box_call(k.unwrap, ls, &ps, t), self.box_call(k2.unwrap, ls2, &qs, s));
                if let (Some(a), Some(b)) = (self.eta_fields(u), self.eta_fields(v)) {
                    let (p, q, r) = (Ev::Het(self.box_path(k, ls, &ps, Some(t)).1), self.congr(a, b), Ev::Het(self.box_path(k2, ls2, &qs, Some(s)).1));
                    let (p, r) = (self.trans(t, p, u, q, v), self.sym(r, s, v));
                    return (t, s, self.trans(t, p, v, r, s));
                }
            }
            fail!("hard-proof", "stuck: {} ≟ {}", self.cx.show(t, 3), self.cx.show(s, 3))
        }
    }
    /// Quot.rec, a primitive of base, goes to Lean's body where it meets that body: the two agree at each Quot.mk.
    fn quot_body(&mut self, e: E, other: E) -> Option<(E, Ev)> {
        let (h, xs) = self.cx.spine(e);
        let Const(c, ls) = self.cx.n(h) else { return None };
        if ci(c).kind != CK::Quot || !ci(c).eta || xs.len() < 6 { return None }
        if !match self.cx.n(self.cx.head(other)) { Proj(..) => true, Const(d, _) => ci(d).kind == CK::Rec, _ => false } { return None }
        let (ls, v, l) = (self.cx.ls(ls), self.cx.value(h).0, self.cx.above(&xs));
        let quot = self.cx.call("Quot", &ls[..1], &xs[..2]);
        let (q, a) = (self.cx.local(l, quot, DATA), self.cx.local(l, xs[0], DATA));
        let ys = [&xs[..5], &[q]].concat();
        let (r, u, t) = (self.cx.apps(h, &ys), self.cx.beta(v, &ys), self.cx.beta(xs[2], &[q]));
        let p = self.cx.call("Eq", &ls[1..], &[t, r, u]);
        let (motive, fa) = (self.cx.bind(Lam, &[q], p), self.cx.beta(xs[3], &[a]));
        let ta = self.cx.infer(fa);
        let mk = self.cx.call("Eq.refl", &ls[1..], &[ta, fa]);
        let mk = self.cx.bind(Lam, &[a], mk);
        let proof = self.cx.call("Quot.ind", &ls[..1], &[xs[0], xs[1], motive, mk, xs[5]]);
        let [p, r, u] = [p, r, u].map(|x| self.cx.subst(x, &[q], &xs[5..6]));
        let path = self.sh(crate::sig::Shape::Path);
        let ev = Ev::Path(self.check(proof, p, path));
        Some(self.follow(r, u, ev, &xs[6..]))
    }
    fn eta_soft(&mut self, e: E) -> E {
        let t = self.type_whnf(e);
        let Pi(d, _) = self.cx.n(t) else { fail!("paths", "η: {}", self.cx.show(t, 3)) };
        let v = self.cx.mk(Var(0));
        let b = self.cx.app(e, v);
        self.cx.remk(t, Lam(d, b))
    }
    /// η for a structure whose twin has it as a path.
    fn eta_step(&mut self, e: E) -> Option<(E, Ev)> {
        if self.cx.is_ctor_app(e) { return None }
        let w = self.type_whnf(e);
        let f = crate::ind::made(self, w, "eta", true, "")?;
        let (a, x) = (self.eta_fields(e)?, self.val(e));
        let p = Ev::Path(self.l.o.app(f, x));
        Some((a, self.sym(p, a, e)))
    }
    /// The rule of its recursor.
    fn made_step(&mut self, f: E, rec: &Rec, xs: &[E]) -> (E, Ev) {
        let mi = rec.major();
        let (w, ev) = self.whnf_ev(xs[mi]);
        let (w, ev) = match self.eta_step(w) { Some((a, p)) => (a, self.trans(xs[mi], ev, w, p, a)), None => (w, ev) };
        if ev != Ev::Refl { let mut ys = vec![To::Follow; xs.len()]; ys[mi] = To::By(w, ev); return self.along(f, f, Ev::Refl, xs, &ys) }
        let (r, fs) = (self.cx.apps(f, &xs[..=mi]), self.cx.spine(w).1);
        let u = self.cx.beta(xs[mi - 1], &fs[rec.params..]);
        let (t, ty) = (self.type_whnf(w), self.cx.infer(r));
        let l = self.alev(ty);
        let (iota, eta) = (crate::ind::made(self, t, "iota", true, &l).unwrap(), crate::ind::made(self, t, "eta", true, "").unwrap());
        let y = self.fresh(t, t, DATA, xs);
        let m = self.cx.beta(xs[rec.params], &[y]);
        let (m, v, e, x) = (self.ty(m), self.v(y, false), self.val(w), self.val(u));
        let (m, eta) = (self.l.o.lam(v, m), self.l.o.app(eta, e));
        self.one_type(r, u);
        let ev = Ev::Path(self.l.o.apps(iota, &[e, m, eta, x]));
        self.follow(r, u, ev, &xs[mi + 1..])
    }
    /// A term of a structure as its constructor at its fields.
    fn eta_fields(&mut self, e: E) -> Option<E> {
        if self.cx.is_ctor_app(e) { return Some(e) }
        let t = self.type_whnf(e);
        let (f, mut xs) = self.cx.spine(t);
        let Const(s, ls) = self.cx.n(f) else { return None };
        if ci(s).kind != CK::Ind || !ci(s).eta { return None }
        let Kind::Ind(ind) = &decl(s).kind else { unreachable!() };
        for i in 0..ci(ind.ctors[0]).n & 0xffff { xs.push(self.cx.mk(Proj(s, i, e))) }
        let c = self.cx.mk(Const(ind.ctors[0], ls));
        Some(self.cx.apps(c, &xs))
    }
}

// Repair
/// The constants whose types and bodies get casts: those that the files in TR_REPAIR list (paths, with : between), and those in base/REPAIR.txt.
pub fn repaired(c: Name) -> bool {
    static LIST: std::sync::LazyLock<Set<Name>> = std::sync::LazyLock::new(|| {
        let mut text = include_str!("../base/REPAIR.txt").to_string();
        for f in std::env::var("TR_REPAIR").unwrap_or_default().split(':').filter(|f| !f.is_empty()) { text += &std::fs::read_to_string(f).unwrap() }
        text.lines().filter_map(find).collect()
    });
    LIST.contains(&c) || FOUND.read().unwrap().contains(&c)
}
/// And those whose data met a hard step in the first pass of a run (repaired.txt).
pub static FOUND: std::sync::LazyLock<std::sync::RwLock<Set<Name>>> = std::sync::LazyLock::new(Default::default);
impl Cx {
    /// Equal by soft steps and by operations that antt bears in unary: enough for the types of data.
    pub fn bears(&mut self, a: E, b: E) -> bool {
        if a == b { return true }
        let m = self.mark();
        if !self.defeq(a, b) { return false }
        let t = self.take(m);
        let Some(t) = (if self.is_hard(t) { self.bearable(t) } else { Some(t) }) else { return false };
        self.push(t);
        true
    }
    fn easy(&mut self, a: E, b: E) -> bool {
        if a == b { return true }
        let m = self.mark();
        if !self.defeq(a, b) { return false }
        let t = self.take(m);
        if self.is_hard(t) { return false }
        self.push(t);
        true
    }
    /// a, as a term of the type d, which Lean finds equal to its own.
    pub fn lean_cast(&mut self, a: E, d: E) -> E {
        let t = self.infer(a);
        let u = self.sort_of(t);
        let (u1, su) = (self.lsucc(u), self.mk(Sort(u)));
        let (v0, v1) = (self.mk(Var(0)), self.mk(Var(1)));
        let e = self.call("Eq", &[u1], &[su, t, v0]);
        let m = self.mk(Lam(e, v1));
        let (m, h) = (self.mk(Lam(su, m)), self.call("Eq.refl", &[u1], &[su, t]));
        self.call("Eq.rec", &[u, u1], &[su, t, m, a, d, h])
    }
    /// e with Lean's casts put in, so that its data are typed by soft steps; against the type ty if given.
    pub fn repair(&mut self, e: E, ty: Option<E>) -> E {
        let m = self.mark();
        let r = self.in_mode(0, |c| { let r = c.rep(e, &mut Map::default()); match ty { Some(d) => c.fit(r, d), None => r } });
        self.drop_to(m);
        r
    }
    fn fit(&mut self, a: E, d: E) -> E {
        if self.is_proof(a) { return a }
        let t = self.infer(a);
        if self.bears(t, d) { a } else { self.lean_cast(a, d) }
    }
    /// a, with a type whose soft normal form has the shape, and that form.
    fn expose(&mut self, a: E, t: E, shape: fn(&Cx, E) -> bool, memo: &mut Map<E, E>) -> (E, E) {
        if shape(self, t) { return (a, t) }
        let w = self.in_mode(SOFT, |c| c.whnf(t));
        if shape(self, w) { return (a, w) }
        let w = self.whnf(t);
        let w = self.rep(w, memo);
        (if self.is_proof(a) { a } else { self.lean_cast(a, w) }, w)
    }
    fn rep_type(&mut self, a: E, memo: &mut Map<E, E>) -> E {
        let a = self.rep(a, memo);
        let t = self.infer(a);
        self.expose(a, t, |c, t| matches!(c.n(t), Sort(_)), memo).0
    }
    fn rep(&mut self, e: E, memo: &mut Map<E, E>) -> E {
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return e }
        if let Some(&r) = memo.get(&e) { return r }
        let m = self.mark();
        let r = match self.n(e) {
            Lam(a, b) | Pi(a, b) => {
                let a = self.rep_type(a, memo);
                let x = self.local(self.above(&[e, a]), a, 0);
                let b = self.inst(b, &[x]);
                let lam = matches!(self.n(e), Lam(..));
                let b = if lam { self.rep(b, memo) } else { self.rep_type(b, memo) };
                let b = self.abstr(b, &[x]);
                self.remk(e, if lam { Lam(a, b) } else { Pi(a, b) })
            }
            Let(a, v, b) => if !self.is_prop(a) { let b = self.inst(b, &[v]); self.rep(b, memo) } else {
                let (a, v) = (self.rep_type(a, memo), self.rep(v, memo));
                let x = self.local(self.above(&[e, a]), a, 0);
                let b = self.inst(b, &[x]);
                let b = self.rep(b, memo);
                let b = self.abstr(b, &[x]);
                self.remk(e, Let(a, v, b))
            },
            Proj(s, i, x) => {
                let x = self.rep(x, memo);
                let t = self.infer(x);
                let x = self.expose(x, t, |c, t| c.head_const(t).is_some_and(|k| ci(k).kind == CK::Ind), memo).0;
                self.mk(Proj(s, i, x))
            }
            _ => {
                let (h, xs) = self.spine(e);
                match self.n(h) {
                    Lam(a, b) if !self.is_prop(a) => { let b = self.inst(b, &xs[..1]); let r = self.apps(b, &xs[1..]); self.rep(r, memo) }
                    Let(a, v, b) if !self.is_prop(a) => { let b = self.inst(b, &[v]); let r = self.apps(b, &xs); self.rep(r, memo) }
                    _ => {
                        let mut f = self.rep(h, memo);
                        let mut t = self.infer(f);
                        for a in xs {
                            (f, t) = self.expose(f, t, |c, t| matches!(c.n(t), Pi(..)), memo);
                            let Pi(d, b) = self.n(t) else { fail!("function", "{}", self.show(t, 3)) };
                            let a = self.rep(a, memo);
                            let a = self.fit(a, d);
                            f = self.app(f, a);
                            t = self.inst(b, &[a]);
                        }
                        f
                    }
                }
            }
        };
        self.drop_to(m);
        memo.insert(e, r);
        r
    }
}
