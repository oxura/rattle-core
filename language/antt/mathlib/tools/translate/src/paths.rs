// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds a path where Lean finds two terms equal by a hard step, one that antt doesn't take (kernel.rs), and casts the proof along it.
//! The comparison is replayed: soft steps are left to antt, a hard step is a lemma of the base, and a congruence is a line λ i. t,
//! in which some locals of t move along paths. Only proofs are cast so. Data that need a cast get Lean's own, by `repair`, before they are translated.
use crate::base;
use crate::env::*;
use crate::fail;
use crate::kernel::*;
use crate::out::*;
use crate::sig::{Sh, Shape, EL};
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;

/// Evidence that the translations of two terms are equal: antt converts them, or there is a path in their common type,
/// or a path between the pairs of type and term (H in Base.Paths).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ev { Refl, Path(A), Het(A) }
#[derive(Default)]
pub struct Memo { eq: Map<(E, E), (Ev, T)>, whnf: Map<E, (E, Ev, T)>, dims: Map<u32, V>, untwin: Map<E, E>, wide: Map<E, bool>, depth: u32 }
/// The local x goes from one term to another. Its value is `path` at the line's variable.
struct Move { x: E, from: E, to: E, path: A }
/// The locals that move have levels above base.
struct Motion { base: u32, mv: Vec<Move> }
/// Where an argument goes: it stays as far as its type allows, or it goes to a term that Lean finds equal, or to a term by the given evidence.
#[derive(Clone, Copy)]
enum To { Follow, At(E), By(E, Ev) }
/// antt would take too long to count down from a larger numeral.
const WIDE: f64 = 20_000.0;

/// term is a proof of `from`, which Lean finds equal to `to` with the hard trace t. Gives a proof of `to`, and fails for data.
pub fn cast(tr: &mut Tr, term: A, from: E, to: E, proof: bool, t: T) -> A {
    if !proof {
        let n = tr.cx.needs(t);
        fail!("hard-data", "{:?}: {} ≟ {}", n.hard, tr.cx.show(from, 3), tr.cx.show(to, 3))
    }
    let ev = tr.eq(from, to);
    tr.carry(term, from, to, ev)
}
/// As cast, where `from` and `to` are equal by soft steps but have large numerals in them. None if no cast is needed.
pub fn over_numerals(tr: &mut Tr, term: A, from: E, to: E) -> Option<A> {
    if !tr.wide(from) && !tr.wide(to) { return None }
    if tr.respelled(from, to, &mut Set::default()) { return None }
    let ev = tr.at_variables(from, to);
    (ev != Ev::Refl).then(|| tr.carry(term, from, to, ev))
}
/// A proof of the equation p in the shape s, if its sides are equal by a hard step.
pub fn refl(tr: &mut Tr, p: E, s: Sh) -> Option<A> {
    let (f, xs) = tr.cx.spine(p);
    if tr.cx.head_const(f) != Some(tr.known.eq) || xs.len() != 3 || xs[1] == xs[2] || tr.cx.is_prop(xs[0]) { return None }
    let m = tr.cx.mark();
    let yes = tr.cx.defeq(xs[1], xs[2]);
    let t = tr.cx.take(m);
    if !yes || !tr.cx.is_hard(t) { return None }
    let ev = tr.eq(xs[1], xs[2]);
    tr.has_type(xs[1], xs[0]);
    let (h, path) = (tr.as_path(ev, xs[1], xs[2]), tr.sh(Shape::Path));
    Some(if s == EL { tr.to_el(h, path, p) } else { h })
}
/// term, a proof of t, as a proof of the weak head normal form of t. It fails for data.
pub fn cast_whnf(tr: &mut Tr, term: A, t: E, proof: bool) -> (A, E) {
    if !proof { fail!("hard-data", "the normal form of {}", tr.cx.show(t, 3)) }
    let (w, ev) = tr.whnf_ev(t);
    (tr.carry(term, t, w, ev), w)
}

impl Tr {
    /// Tr::check, and again on the repaired term if data met a hard step.
    pub fn check_repaired(&mut self, e: E, p: E, s: Sh) -> A {
        let (m, aux) = (self.cx.mark(), self.l.aux.len());
        match attempt(|| self.check(e, p, s)) {
            Ok(a) => a,
            Err(f) if f.kind == "hard-data" => {
                self.cx.drop_to(m);
                if self.l.aux.len() > aux { self.l.forget_proofs() }
                self.l.aux.truncate(aux);
                (self.l.in_proof, self.l.paths.depth, self.cx.k.mode) = (true, 0, 0);
                let e = self.cx.repair(e, None);
                self.check(e, p, s)
            }
            Err(f) => std::panic::resume_unwind(Box::new(f)),
        }
    }
    fn carry(&mut self, term: A, from: E, to: E, ev: Ev) -> A {
        if ev == Ev::Refl { return term }
        let p = self.as_path(ev, from, to);
        let (a, b) = (self.val(from), self.val(to));
        self.l.o.call("El-cast", "", &[a, b, p, term])
    }
    fn softly<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { self.cx.in_mode(SOFT, f) }
    /// Asks what Lean does, hard steps included, and drops the trace.
    fn oracle<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { self.cx.quiet(|c| c.in_mode(0, f)) }
    fn must_soft(&mut self, a: E, b: E) { if !self.soft(a, b) { fail!("paths", "not equal by soft steps: {} ≟ {}", self.cx.show(a, 4), self.cx.show(b, 4)) } }
    /// Adds to the trace what antt needs to see that a has the type t.
    fn has_type(&mut self, a: E, t: E) { let u = self.cx.infer(a); self.must_soft(u, t) }
    fn one_type(&mut self, a: E, b: E) { if a != b { let u = self.cx.infer(b); self.has_type(a, u) } }
    fn type_whnf(&mut self, e: E) -> E { let t = self.cx.infer(e); self.softly(|c| c.whnf(t)) }

    fn deeper(&mut self, t: E, s: E) {
        self.cx.tick();
        self.l.paths.depth += 1;
        if self.l.paths.depth > 5000 { fail!("paths", "nested too deeply: {} ≟ {}", self.cx.show(t, 4), self.cx.show(s, 4)) }
    }

    /// The level of e's type, that type as a value, and e.
    fn point(&mut self, e: E) -> (String, A, A) { let t = self.cx.infer(e); (self.alev(t), self.val(t), self.val(e)) }
    fn path_ty(&mut self, t: E, a: E, b: E) -> A { let (l, u, a, b) = (self.alev(t), self.ty(t), self.val(a), self.val(b)); self.l.o.path(&l, u, a, b) }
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
            Ev::Het(h) => { self.one_type(a, b); let ((l, u, x), y) = (self.point(a), self.val(b)); self.l.o.call("H-path", &l, &[u, x, y, h]) }
        }
    }
    fn as_het(&mut self, ev: Ev, a: E, b: E) -> A {
        match ev {
            Ev::Het(h) => h,
            Ev::Refl => { let (l, u, x) = self.point(a); self.l.o.call("H-refl", &l, &[u, x]) }
            Ev::Path(p) => { let ((l, u, x), y) = (self.point(a), self.val(b)); self.l.o.call("H-of", &l, &[u, x, y, p]) }
        }
    }
    fn sym(&mut self, ev: Ev, a: E, b: E) -> Ev {
        match ev {
            Ev::Refl => ev,
            Ev::Path(p) => { let t = self.cx.infer(a); let (l, u, x, y) = (self.alev(t), self.ty(t), self.val(a), self.val(b)); Ev::Path(self.l.o.call("P-sym", &l, &[u, x, y, p])) }
            Ev::Het(h) => { let ((l, u, x), (_, v, y)) = (self.point(a), self.point(b)); Ev::Het(self.l.o.call("H-sym", &l, &[u, x, v, y, h])) }
        }
    }
    fn trans(&mut self, a: E, p: Ev, b: E, q: Ev, c: E) -> Ev {
        match (p, q) {
            (Ev::Refl, r) | (r, Ev::Refl) => r,
            (Ev::Path(p), Ev::Path(q)) => {
                let t = self.cx.infer(a);
                let (l, u, x, y, z) = (self.alev(t), self.ty(t), self.val(a), self.val(b), self.val(c));
                Ev::Path(self.l.o.call("P-trans", &l, &[u, x, y, z, p, q]))
            }
            _ => {
                let (p, q) = (self.as_het(p, a, b), self.as_het(q, b, c));
                let ((l, u, x), (_, v, y), (_, w, z)) = (self.point(a), self.point(b), self.point(c));
                Ev::Het(self.l.o.call("H-trans", &l, &[u, x, v, y, w, z, p, q]))
            }
        }
    }

    fn motion(&mut self, es: &[E]) -> Motion { Motion { base: self.cx.above(es), mv: vec![] } }
    /// e at the start or the end of the motion.
    fn end(&mut self, mo: &Motion, e: E, to: bool) -> E {
        if self.cx.level(e) <= mo.base { return e }
        let (xs, ys): (Vec<E>, Vec<E>) = mo.mv.iter().map(|m| (m.x, if to { m.to } else { m.from })).unzip();
        self.cx.subst(e, &xs, &ys)
    }
    /// λ i. body, with lets for the moving locals in es.
    fn dim_line(&mut self, mo: &Motion, es: &[E], body: A) -> A {
        let (mut todo, mut seen) = (es.to_vec(), Set::default());
        while let Some(e) = todo.pop() {
            if self.cx.level(e) <= mo.base || !seen.insert(e) { continue }
            if let Local(_, t, _) = self.cx.n(e) { todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
        }
        let i = match self.l.paths.dims.get(&mo.base) { Some(&i) => i, None => {
            let i = self.l.o.new_var("i", mo.base * 2);
            self.l.paths.dims.insert(mo.base, i);
            i
        } };
        let (iv, mut r) = (self.l.o.var(i), body);
        for m in mo.mv.iter().rev() {
            if !seen.contains(&m.x) { continue }
            let (v, t, x) = (self.v(m.x, false), self.local_ty(m.x, false), self.l.o.app(m.path, iv));
            r = self.l.o.mk(AN::Let(v, t, x, r));
        }
        self.l.o.lam(i, r)
    }
    /// The two ends of e and its line, where e's type t doesn't move.
    fn plain_line(&mut self, mo: &Motion, e: E, t: E) -> (E, E, A) {
        let (a, b, v) = (self.end(mo, e, false), self.end(mo, e, true), self.val(e));
        self.has_type(a, t); self.has_type(b, t);
        let (u, l) = (self.path_ty(t, a, b), self.dim_line(mo, &[e], v));
        (a, b, self.l.o.mk(AN::Ann(u, l)))
    }
    /// The two ends of e, and why they are equal.
    fn finish(&mut self, mo: &Motion, e: E) -> (E, E, Ev) {
        if self.cx.level(e) <= mo.base { return (e, e, Ev::Refl) }
        let t = self.cx.infer(e);
        let t0 = self.end(mo, t, false);
        if t == t0 || self.cx.bounded(3000, |c| c.in_mode(SOFT, |c| c.deq(t, t0))) == Some(true) { let (a, b, p) = self.plain_line(mo, e, t0); return (a, b, Ev::Path(p)) }
        let (a, b, t1) = (self.end(mo, e, false), self.end(mo, e, true), self.end(mo, t, true));
        self.has_type(a, t0); self.has_type(b, t1);
        let (l, u, x) = self.point(e);
        let xs = [self.val(t0), self.val(a), self.val(t1), self.val(b)];
        let (h, body) = (self.l.o.call("H", &l, &xs), self.l.o.tuple(&[u, x]));
        let r = self.dim_line(mo, &[e, t], body);
        (a, b, Ev::Het(self.l.o.mk(AN::Ann(h, r))))
    }
    /// A local of the type d that goes from a to b, or a itself if nothing moves.
    fn moving(&mut self, mo: &mut Motion, d: E, a: E, b: E, ev: Ev) -> E {
        let still = self.cx.level(d) <= mo.base;
        if still && ev == Ev::Refl { return a }
        let path = if still { self.has_type(a, d); self.as_path(ev, a, b) } else {
            let s = self.cx.infer(d);
            let s = self.softly(|c| c.whnf(s));
            let (d0, d1, l) = self.plain_line(mo, d, s);
            self.has_type(a, d0); self.has_type(b, d1);
            let xs = [self.val(d0), self.val(a), self.val(d1), self.val(b), l, self.as_het(ev, a, b)];
            let lev = self.alev(d0);
            self.l.o.call("H-over", &lev, &xs)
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
        let xs = [self.val(d0), self.val(d1), l, self.check(a, d0, EL)];
        let path = self.l.o.call("El-over", "", &xs);
        let x = self.cx.local(mo.base + 1 + mo.mv.len() as u32, d, proof_tag(EL));
        mo.mv.push(Move { x, from: a, to: b, path });
        x
    }
    /// A Π-type over moving locals that goes from p to q.
    fn moving_pi(&mut self, mo: &mut Motion, p: E, q: E) -> E {
        let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(p), self.cx.n(q)) else { fail!("paths", "not function types: {} and {}", self.cx.show(p, 3), self.cx.show(q, 3)) };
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
    /// f, a term over moving locals, at arguments that go from xs to ys.
    fn moving_args(&mut self, mo: &mut Motion, mut f: E, xs: &[E], ys: &[To]) -> E {
        let mut t = self.cx.infer(f);
        for (&a, &y) in xs.iter().zip(ys) {
            if !matches!(self.cx.n(t), Pi(..)) { t = self.softly(|c| c.whnf(t)) }
            if !matches!(self.cx.n(t), Pi(..)) {
                let (g, h, ev) = self.finish(mo, f);
                mo.mv.clear();
                (f, t) = self.moving_fun(mo, g, h, ev);
            }
            let Pi(d, b) = self.cx.n(t) else { fail!("paths", "not a function type: {}", self.cx.show(t, 4)) };
            let z = if self.cx.is_prop(d) { self.moving_proof(mo, d, a, match y { To::Follow => a, To::At(y) | To::By(y, _) => y }) } else {
                let (y, ev) = match y {
                    To::By(y, ev) => (y, ev),
                    To::At(y) => (y, self.eq(a, y)),
                    To::Follow => {
                        let (u, d1) = (self.cx.infer(a), self.end(mo, d, true));
                        if self.cx.level(d) <= mo.base || self.soft(u, d1) { (a, Ev::Refl) } else {
                            let y = self.cx.lean_cast(a, d1);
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
    /// Where f xs goes and why, if f goes to g by ev and xs go to ys.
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
                let back = self.cx.lean_cast(y, a);
                let ev = self.k_het(back);
                let (k, vb, w) = (self.as_het(ev, back, y), self.val(back), self.v(y, false));
                let (k, vb, l) = (self.l.o.lam(w, k), self.l.o.lam(w, vb), format!("{}, {lb}", self.alev(a)));
                (back, self.l.o.call("H-back", &l, &[va, va2, p, fam, f, vb, k]))
            };
            let u = self.cx.inst(b, &[back]);
            let (tu, tw) = (self.cx.infer(u), self.cx.subst(tb, &[x], &[back]));
            self.must_soft(tu, tw);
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

    /// The levels and the arguments of the translation of e, a use of a constant of the base.
    fn text_args(&mut self, e: E) -> (String, Vec<A>) {
        let (mut a, mut r) = (self.val(e), vec![]);
        loop {
            match self.l.o.n(a) {
                AN::App(f, x) | AN::Named(f, _, _, x) => { r.push(x); a = f }
                AN::Global(_, l) => { r.reverse(); return (self.l.o.text(l).to_string(), r) }
                _ => fail!("paths", "the translation isn't an application of a constant: {}", self.cx.show(e, 2)),
            }
        }
    }
    /// The base's lemma for a hard step of the constant f, by its part in NAMES.tsv.
    fn lemma(&mut self, f: E, part: &str) -> String {
        let Const(c, ls) = self.cx.n(f) else { unreachable!() };
        let u = self.use_sig(c, ls).0;
        match base::row(u.item, part) { Some(r) => r.antt.clone(), None => fail!("hard-proof", "the base has no {part} lemma for {}", show(c)) }
    }
    /// r is Eq.rec α a motive m b t. Gives why it is equal to m.
    fn k_het(&mut self, r: E) -> Ev {
        let xs = self.cx.spine(r).1;
        let (l, a) = self.text_args(r);
        let m = self.val(xs[2]);
        let t = self.cx.infer(xs[3]);
        let Const(_, ls) = self.cx.n(self.cx.head(r)) else { unreachable!() };
        let u = self.cx.ls(ls)[1];
        let h = self.cx.call("Eq.refl", &[u], &[xs[0], xs[1]]);
        let want = self.cx.beta(xs[2], &[xs[1], h]);
        self.must_soft(t, want);
        Ev::Het(self.l.o.call("Eq-rec-H", &l, &[a[0], a[1], a[2], m, a[4], a[5], a[6]]))
    }
    /// Lean's rule K: Eq.rec or HEq.rec on any proof of a = a gives its minor premise.
    fn k_step(&mut self, f: E, rec: &Rec, xs: &[E]) -> Option<(E, Ev)> {
        let (mi, first) = (rec.major(), rec.params + rec.motives + rec.minors);
        let (r, m, rest) = (self.cx.apps(f, &xs[..=mi]), xs[first - 1], &xs[mi + 1..]);
        let goal: Vec<E> = xs[..rec.params].iter().rev().take(rec.indices).rev().copied().collect();
        let lemma = self.lemma(f, "K");
        let plain = |tr: &mut Tr, r: E| {
            let (l, mut a) = tr.text_args(r);
            // The lemma doesn't take the indices: b for Eq.rec, and β, its code (if α has one) and b for HEq.rec.
            let t = a.pop().unwrap();
            a.truncate(if rec.indices == 1 || a.len() == 8 { 5 } else { 4 });
            a.push(t);
            tr.one_type(r, m);
            Ev::Path(tr.l.o.call(&lemma, &l, &a))
        };
        let mark = self.cx.mark();
        let ev = if (0..rec.indices).all(|i| self.soft(xs[first + i], goal[i])) { plain(self, r) } else {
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
    /// Acc.rec unfolds once on any proof.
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
    /// The major premise xs[mi] of f xs goes to its normal form.
    fn major_step(&mut self, f: E, xs: &[E], mi: usize, params: usize, indices: usize) -> Option<(E, Ev)> {
        let (w, ev) = self.whnf_ev(xs[mi]);
        if ev == Ev::Refl { return None }
        let mut ys = vec![To::Follow; xs.len()];
        let (t, u) = (self.cx.infer(xs[mi]), self.cx.infer(w));
        if !self.soft(t, u) {
            let u = self.softly(|c| c.whnf(u));
            let ps = self.cx.spine(u).1;
            if ps.len() != params + indices { fail!("paths", "the type of a major premise has other arguments than expected: {}", self.cx.show(u, 3)) }
            for i in 0..params { ys[i] = To::At(ps[i]) }
            for i in 0..indices { ys[mi - indices + i] = To::At(ps[params + i]) }
        }
        ys[mi] = To::By(w, ev);
        Some(self.along(f, f, Ev::Refl, xs, &ys))
    }
    /// Reduces the projection or recursor at the head of e, if Lean can.
    fn step(&mut self, e: E, cheap: bool) -> Option<(E, Ev)> {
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
                if self.cx.is_proof(xs[rec.major()]) {
                    if rec.ind != known().acc { fail!("hard-proof", "{} computes on a proof", show(c)) }
                    return Some(self.acc_step(h, c, rec, &xs));
                }
                self.major_step(h, &xs, rec.major(), rec.params, rec.indices)
            }
            _ => None,
        }
    }
    fn proj_step(&mut self, e: E) -> Option<(E, Ev)> { if let Proj(..) = self.cx.n(self.cx.head(e)) { self.step(e, false) } else { None } }
    /// The numeral that a reduces to.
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
    /// Cx::delta, with evidence.
    fn delta_ev(&mut self, e: E, h: E, k: CI) -> Option<(E, Ev)> {
        if let Some(u) = self.softly(|c| c.delta(e, h, k)) { return Some((u, Ev::Refl)) }
        self.oracle(|c| c.delta(e, h, k))?;
        let xs = self.cx.spine(e).1;
        let o = self.untwinned(h);
        if o != h && (xs.len() != 2 || self.oracle(|c| c.nat_op(e, k.op)).is_none()) {
            let ev = self.eq(h, o);
            return Some(self.follow(h, o, ev, &xs));
        }
        if xs.len() != 2 { fail!("hard-proof", "antt can't unfold {}", self.cx.show(h, 1)) }
        if let Some(r) = self.oracle(|c| c.nat_op(e, k.op)) {
            let (a, b) = (self.nat_ev(xs[0]), self.nat_ev(xs[1]));
            let (u, ev) = self.along(h, h, Ev::Refl, &xs, &[To::By(a.0, a.1), To::By(b.0, b.1)]);
            let u = if ev == Ev::Refl { self.cx.apps(h, &[a.0, b.0]) } else { u };
            if self.softly(|c| c.delta(u, h, k)).is_some() { return Some((r, ev)) }
            let lemma = self.lemma(h, "native");
            let (x, y, t) = (self.val(a.0), self.val(b.0), self.cx.infer(r));
            let (p, ty) = (self.l.o.call(&lemma, "", &[x, y]), self.path_ty(t, u, r));
            let p = Ev::Path(self.l.o.mk(AN::Ann(ty, p)));
            return Some((r, self.trans(e, ev, u, p, r)));
        }
        let (a, b) = (self.whnf_ev(xs[0]), self.whnf_ev(xs[1]));
        if a.1 == Ev::Refl && b.1 == Ev::Refl { fail!("hard-proof", "antt can't unfold {}", self.cx.show(h, 1)) }
        Some(self.along(h, h, Ev::Refl, &xs, &[To::By(a.0, a.1), To::By(b.0, b.1)]))
    }
    fn whnf_ev(&mut self, e: E) -> (E, Ev) {
        if let Some(&(w, ev, t)) = self.l.paths.whnf.get(&e) { self.cx.push(t); return (w, ev) }
        self.deeper(e, e);
        let m = self.cx.mark();
        let (mut cur, mut acc) = (e, Ev::Refl);
        let w = loop {
            let w = self.softly(|c| c.whnf(cur));
            let next = match self.cx.height(w) { Some((h, k)) => self.delta_ev(w, h, k), None => self.step(w, false) };
            let Some((u, ev)) = next else { break w };
            self.one_type(w, cur);
            acc = self.trans(e, acc, cur, ev, u);
            cur = u;
            self.cx.squash(m);
        };
        if acc != Ev::Refl { self.one_type(w, cur) }
        let t = self.cx.squash(m);
        self.l.paths.depth -= 1;
        self.l.paths.whnf.insert(e, (w, acc, t));
        (w, acc)
    }

    /// Why t and s are equal. They are data, and Lean finds them equal.
    fn eq(&mut self, t: E, s: E) -> Ev {
        if t == s { return Ev::Refl }
        if let Some(&(ev, tr)) = self.l.paths.eq.get(&(t, s)) { self.cx.push(tr); return ev }
        self.deeper(t, s);
        let m = self.cx.mark();
        let (a, b) = (self.cx.infer(t), self.cx.infer(s));
        let ev = if self.is_image(t, s) { self.to_image(t, s) }
            else if self.is_image(s, t) { let ev = self.eq(s, t); self.sym(ev, s, t) }
            else if self.soft(a, b) && self.soft(t, s) { Ev::Refl }
            else { self.cx.drop_to(m); self.or_none(50_000_000, |tr| tr.by_twins(t, s)).unwrap_or_else(|| self.walk(t, s)) };
        let tr = self.cx.squash(m);
        self.l.paths.depth -= 1;
        self.l.paths.eq.insert((t, s), (ev, tr));
        ev
    }
    /// Does e have a numeral above WIDE?
    pub fn wide(&mut self, e: E) -> bool {
        match self.cx.n(e) {
            Nat(i) => self.cx.nats[i as usize].approx() > WIDE,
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
    /// Around their large numerals, a and b differ only in how they spell operations that are shut, so antt computes nothing.
    fn respelled(&mut self, a: E, b: E, seen: &mut Set<(E, E)>) -> bool {
        if a == b || !self.wide(a) && !self.wide(b) || !seen.insert((a, b)) { return true }
        if let (Lam(t, x), Lam(u, y)) | (Pi(t, x), Pi(u, y)) = (self.cx.n(a), self.cx.n(b)) { return self.respelled(t, u, seen) && self.respelled(x, y, seen) }
        let (mut x, mut y) = (self.cx.spine(a), self.cx.spine(b));
        if x.0 != y.0 || self.cx.head_const(a).is_some_and(|c| decl(c).proj.is_some()) {
            let (u, v) = (self.cx.reduce(a), self.cx.reduce(b));
            (x, y) = (self.cx.spine(u), self.cx.spine(v));
        }
        let still = match self.cx.n(x.0) { Const(c, _) => ci(c).kind != CK::Def || !is_open(c) || self.cx.is_prop_head(c), Local(..) | Var(_) => true, _ => false };
        still && x.0 == y.0 && x.1.len() == y.1.len() && x.1.iter().zip(&y.1).all(|(&p, &q)| self.respelled(p, q, seen))
    }
    /// e with the originals for its twins (twin.rs).
    fn untwinned(&mut self, e: E) -> E {
        if let Const(k, ls) = self.cx.n(e) { return match env().twinned.get(&k) { Some(&o) if ci(k).kind == CK::Def => self.cx.mk(Const(o, ls)), _ => e } }
        if let Some(&r) = self.l.paths.untwin.get(&e) { return r }
        let n = self.cx.n(e).map(|x, _| self.untwinned(x));
        let r = self.cx.remk(e, n);
        self.l.paths.untwin.insert(e, r);
        r
    }
    /// Is s the term t over twins?
    fn is_image(&mut self, t: E, s: E) -> bool { let u = self.untwinned(s); u != s && (u == t || self.cx.twin_image(t, s)) }
    /// From c to its twin.
    fn twin_path(&mut self, c: E, twin: E) -> Ev {
        let Const(k, ls) = self.cx.n(c) else { unreachable!() };
        let name = env().twin[&k].1;
        if crate::level::item_mask(self.l.item).0 == name {
            let (u, v) = (self.cx.unfold(c, c), self.cx.unfold(twin, twin));
            if self.is_image(u, v) { return self.eq(u, v) }
            let w = self.untwinned(v);
            self.must_soft(u, w);
            return self.eq(w, v);
        }
        let (h, path) = (self.cx.mk(Const(name, ls)), self.sh(Shape::Path));
        let p = self.cx.infer(h);
        Ev::Path(self.check(h, p, path))
    }
    /// From t to s, which is t over twins, by a congruence at each node. Nothing is computed.
    fn to_image(&mut self, t: E, s: E) -> Ev {
        // An open head may stand against its function over twins. Two syms write out the ends there, so that antt meets t's own text.
        let (mut f, mut g, mut xs, mut ys) = (t, s, vec![], vec![]);
        loop {
            if self.cx.k.twins.heads.contains(&(f, g)) && self.untwinned(g) != f {
                if f != t { let ev = self.eq(f, g); xs.reverse(); ys.reverse(); let (b, ev) = self.along(f, g, ev, &xs, &ys); self.one_type(b, s); return ev }
                let w = self.untwinned(s);
                self.must_soft(t, w);
                let ev = self.eq(w, s);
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
    /// Where Lean finds t and s equal by computing on large numbers, and their images over twins are equal by soft steps.
    fn by_twins(&mut self, t: E, s: E) -> Option<Ev> {
        let plain = |c: &Cx, e: E| { let (f, xs) = c.spine(e); matches!(c.n(f), Nat(_)) || c.head_const(f).is_some_and(|k| !matches!(ci(k).op, Op::None | Op::Mod)) && xs.len() == 2 && xs.iter().all(|&x| matches!(c.n(x), Nat(_))) };
        if plain(&self.cx, t) && plain(&self.cx, s) { return None }
        let ty = self.type_whnf(t);
        if !matches!(self.cx.n(self.cx.head(ty)), Const(..)) { return None }
        let m = self.cx.mark();
        self.cx.in_mode(0, |c| c.deq(t, s));
        let k = self.cx.take(m);
        if self.cx.hard_kinds(k) != 1 << Hard::BigNat as u8 { return None }
        if let Some(ev) = self.or_none(20_000_000, |tr| tr.by_instance(t, s)) { return Some(ev) }
        let (x, y) = (self.cx.twin_term(t, k), self.cx.twin_term(s, k));
        let (tt, ts) = (self.cx.infer(t), self.cx.infer(s));
        let (u, v) = (self.cx.infer(x), self.cx.infer(y));
        // Where the twins don't serve, antt computes in unary if it can bear that.
        if !(self.cx.twin_image(t, x) && self.cx.twin_image(s, y) && self.soft(u, v) && self.soft(x, y)) {
            self.cx.drop_to(m);
            if let (Some(k), true) = (self.cx.bearable(k), self.soft(tt, ts)) { self.cx.push(k); return Some(Ev::Refl) }
        }
        self.cx.drop_to(m);
        if (self.untwinned(x), self.untwinned(y)) == (x, y) { return None }
        let [a, b] = [(t, x), (s, y)].map(|(t, x)| if self.cx.twin_image(t, x) { t } else { self.untwinned(x) });
        if !(self.soft(u, v) && self.soft(x, y) && self.soft(t, a) && self.soft(s, b)) { self.cx.drop_to(m); return None }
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
        let (a, b) = (self.cx.konst(c, &[]), self.cx.konst(env().twin.get(&c)?.0, &[]));
        let (d, ty, l) = (self.cx.infer(a), self.cx.infer(t), self.cx.above(&[t, s]));
        let y = self.cx.local(l, d, DATA);
        let u = go(&mut self.cx, t, a, y, &mut Map::default());
        if u == t { return None }
        let m = self.cx.mark();
        self.cx.check_against(u, ty);
        let k = self.cx.take(m);
        let (f, x) = (self.cx.bind(Lam, &[y], u), self.cx.subst(u, &[y], &[b]));
        if self.cx.is_hard(k) || !self.soft(x, s) { return None }
        let ev = self.twin_path(a, b);
        Some(self.along(f, f, Ev::Refl, &[a], &[To::By(b, ev)]).1)
    }
    /// t and s are equal by soft steps, but antt may start to compute on their large numerals.
    /// If they are equal with a variable x + 2 for each such numeral, gives that path at the numerals. Else Refl.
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
    /// f, or None with no trace if it fails or takes more than so many steps.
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
            _ => { self.cx.drop_to(m); (self.l.paths.depth, self.cx.k.mode, self.l.in_proof) = (depth, mode, true); None }
        }
    }
    fn walk(&mut self, t0: E, s0: E) -> Ev {
        let (t, s, ev) = self.walk_on(t0, s0);
        self.one_type(t0, t); self.one_type(s0, s);
        ev
    }
    /// t has gone to u by ev, and u is compared with s.
    fn left(&mut self, t: E, (u, ev): (E, Ev), s: E) -> (E, E, Ev) { let r = self.eq(u, s); (t, s, self.trans(t, ev, u, r, s)) }
    fn right(&mut self, t: E, (u, ev): (E, Ev), s: E) -> (E, E, Ev) { let r = self.eq(t, u); let ev = self.sym(ev, s, u); (t, s, self.trans(t, r, u, ev, s)) }
    fn args_eq(&mut self, t: E, s: E, sure: bool) -> bool {
        if sure { self.oracle(|c| c.eq_args(t, s)) } else { self.oracle(|c| c.bounded(20_000, |c| c.eq_args(t, s))) == Some(true) }
    }
    /// Follows the kernel's comparison. Gives the terms that t and s have become by soft steps, and why these are equal.
    fn walk_on(&mut self, mut t: E, mut s: E) -> (E, E, Ev) {
        let m = self.cx.mark();
        let mut cheap = true;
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
            if let (Proj(c, i, x), Proj(_, j, y)) = (self.cx.n(f), self.cx.n(g)) {
                if i == j && n == n2 {
                    if n == 0 && self.oracle(|c| c.deq(x, y)) { let ev = self.eq(x, y); let (b, ev) = self.proj_line(c, i, x, y, ev); return (t, b, ev) }
                    if n > 0 && self.oracle(|c| c.deq(f, g)) && self.args_eq(t, s, true) { return (t, s, self.congr(t, s)) }
                }
            }
            if cheap { cheap = false; continue }
            if n > 0 && n == n2 && !matches!(self.cx.n(f), Proj(..) | Const(..)) && self.oracle(|c| c.deq(f, g)) && self.args_eq(t, s, true) { return (t, s, self.congr(t, s)) }
            if let Lam(..) = self.cx.n(t) { s = self.eta_soft(s); continue }
            if let Lam(..) = self.cx.n(s) { t = self.eta_soft(t); continue }
            if let Str(i) = self.cx.n(t) { t = self.cx.str_ctor(i); cheap = true; continue }
            if let Str(i) = self.cx.n(s) { s = self.cx.str_ctor(i); cheap = true; continue }
            if let Some(r) = self.quot_body(t, s) { return self.left(t, r, s) }
            if let Some(r) = self.quot_body(s, t) { return self.right(t, r, s) }
            let (a, b) = (self.eta_fields(t), self.eta_fields(s));
            if let (Some(a), Some(b), true) = (a, b, (a, b) != (Some(t), Some(s))) { return (a, b, self.congr(a, b)) }
            fail!("hard-proof", "stuck: {} ≟ {}", self.cx.show(t, 3), self.cx.show(s, 3))
        }
    }
    /// Quot.rec, a primitive of the base, goes to Lean's body for it where it meets that body. The two agree at each Quot.mk.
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
        let path = self.sh(Shape::Path);
        let ev = Ev::Path(self.check(proof, p, path));
        Some(self.follow(r, u, ev, &xs[6..]))
    }
    fn eta_soft(&mut self, e: E) -> E {
        let t = self.type_whnf(e);
        let Pi(d, _) = self.cx.n(t) else { fail!("paths", "not a function type: {}", self.cx.show(t, 3)) };
        let v = self.cx.mk(Var(0));
        let b = self.cx.app(e, v);
        self.cx.remk(t, Lam(d, b))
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

/// Is c in base/REPAIR.txt? Then its type and body are repaired wherever they are used.
pub fn repaired(c: Name) -> bool {
    static LIST: std::sync::LazyLock<Set<Name>> = std::sync::LazyLock::new(|| include_str!("../base/REPAIR.txt").lines().filter_map(find).collect());
    LIST.contains(&c)
}
impl Cx {
    /// As Tr::soft.
    fn soft(&mut self, a: E, b: E) -> bool {
        if a == b { return true }
        let m = self.mark();
        if !self.defeq(a, b) { return false }
        let t = self.take(m);
        if self.is_hard(t) { return false }
        self.push(t);
        true
    }
    /// a as a term of the type d, which Lean finds equal to a's own, by Eq.rec along Eq.refl.
    fn lean_cast(&mut self, a: E, d: E) -> E {
        let t = self.infer(a);
        let u = self.sort_of(t);
        let (u1, su) = (self.lsucc(u), self.mk(Sort(u)));
        let (v0, v1) = (self.mk(Var(0)), self.mk(Var(1)));
        let e = self.call("Eq", &[u1], &[su, t, v0]);
        let m = self.mk(Lam(e, v1));
        let (m, h) = (self.mk(Lam(su, m)), self.call("Eq.refl", &[u1], &[su, t]));
        self.call("Eq.rec", &[u, u1], &[su, t, m, a, d, h])
    }
    /// e with Lean's casts put in, so that its data are typed by soft steps, and have the type ty if it is given.
    pub fn repair(&mut self, e: E, ty: Option<E>) -> E {
        let m = self.mark();
        let r = self.in_mode(0, |c| { let r = c.repair_term(e, &mut Map::default()); match ty { Some(d) => c.fit(r, d), None => r } });
        self.drop_to(m);
        r
    }
    fn fit(&mut self, a: E, d: E) -> E {
        if self.is_proof(a) { return a }
        let t = self.infer(a);
        if self.soft(t, d) { a } else { self.lean_cast(a, d) }
    }
    /// a : t, cast if need be so that soft steps bring its type into the shape, and the type in that shape.
    fn expose(&mut self, a: E, t: E, shape: fn(&Cx, E) -> bool, memo: &mut Map<E, E>) -> (E, E) {
        if shape(self, t) { return (a, t) }
        let w = self.in_mode(SOFT, |c| c.whnf(t));
        if shape(self, w) { return (a, w) }
        let w = self.whnf(t);
        let w = self.repair_term(w, memo);
        (if self.is_proof(a) { a } else { self.lean_cast(a, w) }, w)
    }
    fn repair_type(&mut self, a: E, memo: &mut Map<E, E>) -> E {
        let a = self.repair_term(a, memo);
        let t = self.infer(a);
        self.expose(a, t, |c, t| matches!(c.n(t), Sort(_)), memo).0
    }
    fn repair_term(&mut self, e: E, memo: &mut Map<E, E>) -> E {
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return e }
        if let Some(&r) = memo.get(&e) { return r }
        let m = self.mark();
        let r = match self.n(e) {
            Lam(a, b) | Pi(a, b) => {
                let a = self.repair_type(a, memo);
                let x = self.local(self.above(&[e, a]), a, 0);
                let b = self.inst(b, &[x]);
                let lam = matches!(self.n(e), Lam(..));
                let b = if lam { self.repair_term(b, memo) } else { self.repair_type(b, memo) };
                let b = self.abstr(b, &[x]);
                self.remk(e, if lam { Lam(a, b) } else { Pi(a, b) })
            }
            Let(a, v, b) => if !self.is_prop(a) { let b = self.inst(b, &[v]); self.repair_term(b, memo) } else {
                let (a, v) = (self.repair_type(a, memo), self.repair_term(v, memo));
                let x = self.local(self.above(&[e, a]), a, 0);
                let b = self.inst(b, &[x]);
                let b = self.repair_term(b, memo);
                let b = self.abstr(b, &[x]);
                self.remk(e, Let(a, v, b))
            },
            Proj(s, i, x) => {
                let x = self.repair_term(x, memo);
                let t = self.infer(x);
                let x = self.expose(x, t, |c, t| c.head_const(t).is_some_and(|k| ci(k).kind == CK::Ind), memo).0;
                self.mk(Proj(s, i, x))
            }
            _ => {
                let (h, xs) = self.spine(e);
                match self.n(h) {
                    Lam(a, b) if !self.is_prop(a) => { let b = self.inst(b, &xs[..1]); let r = self.apps(b, &xs[1..]); self.repair_term(r, memo) }
                    Let(a, v, b) if !self.is_prop(a) => { let b = self.inst(b, &[v]); let r = self.apps(b, &xs); self.repair_term(r, memo) }
                    _ => {
                        let mut f = self.repair_term(h, memo);
                        let mut t = self.infer(f);
                        for a in xs {
                            (f, t) = self.expose(f, t, |c, t| matches!(c.n(t), Pi(..)), memo);
                            let Pi(d, b) = self.n(t) else { fail!("function", "not a function type: {}", self.show(t, 3)) };
                            let a = self.repair_term(a, memo);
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
