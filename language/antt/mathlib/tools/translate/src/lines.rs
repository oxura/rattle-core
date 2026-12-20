// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rules that make proofs shorter. tr.rs tries them before it translates a proof as Lean has it.
//! A tree of congrArg, congr, funext and their kin becomes one line: a term t over a variable i of the interval, so that λ i. t is the proof.
//! Eq.mp and Eq.mpr along such a tree become one coe.
use crate::env::*;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::LazyLock;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Rule { Arg, Fun, Congr, Refl, Rfl, Id, Imp, ImpL, ImpR, Forall, Funext, Symm, Trans, Mpr, Mp, OfTrue, EqSelf, EqTrue, Propext, Ndrec, Rec, Subst, AndI, ExI, Inl, Inr, IffI }
/// The constants of Lean that have a rule, each with its number of arguments. There are none if the dump lacks a constant that the rules write.
static RULES: LazyLock<Map<Name, (Rule, usize)>> = LazyLock::new(|| {
    if ["Eq.mp", "Eq.mpr", "congrArg", "Eq.refl", "True.intro", "Iff.mp", "Iff.mpr"].iter().any(|s| find(s).is_none()) { return Map::default() }
    [("congrArg", Rule::Arg, 6), ("congr_arg", Rule::Arg, 6), ("congrFun", Rule::Fun, 6), ("congr_fun", Rule::Fun, 6), ("congrFun'", Rule::Fun, 6), ("congr", Rule::Congr, 8),
     ("Eq.refl", Rule::Refl, 2), ("rfl", Rule::Rfl, 2), ("id", Rule::Id, 2), ("implies_congr", Rule::Imp, 6), ("implies_congr_left", Rule::ImpL, 4), ("implies_congr_right", Rule::ImpR, 4),
     ("forall_congr", Rule::Forall, 4), ("pi_congr", Rule::Forall, 4), ("funext", Rule::Funext, 5), ("Eq.symm", Rule::Symm, 4), ("Eq.trans", Rule::Trans, 6), ("Eq.mpr", Rule::Mpr, 4), ("Eq.mp", Rule::Mp, 4), ("cast", Rule::Mp, 4),
     ("of_eq_true", Rule::OfTrue, 2), ("eq_self", Rule::EqSelf, 2), ("eq_true", Rule::EqTrue, 2), ("propext", Rule::Propext, 3), ("Eq.ndrec", Rule::Ndrec, 6), ("Eq.rec", Rule::Rec, 6), ("Eq.subst", Rule::Subst, 6),
     ("And.intro", Rule::AndI, 4), ("Iff.intro", Rule::IffI, 4), ("Exists.intro", Rule::ExI, 4), ("Or.inl", Rule::Inl, 3), ("Or.inr", Rule::Inr, 3)]
        .iter().filter_map(|&(s, k, n)| Some((find(s)?, (k, n)))).collect()
});

/// A proof with this head is best checked against a type.
pub fn checked(c: Name) -> bool { RULES.get(&c).is_some_and(|r| matches!(r.0, Rule::Arg | Rule::Fun | Rule::Congr | Rule::Refl | Rule::Rfl | Rule::Imp | Rule::ImpL | Rule::ImpR | Rule::Forall | Rule::Funext | Rule::AndI | Rule::ExI | Rule::Inl | Rule::Inr | Rule::IffI)) }
thread_local! { /// Turns the rules off.
    pub static OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) } }
pub fn on() -> bool { !RULES.is_empty() && !OFF.get() }

/// n is the number of parameters. Each pair has the places of two parameters and of the premise that equates them, and whether another parameter's type names the first.
pub struct Congr { n: usize, pairs: Vec<(usize, usize, Option<usize>, bool)> }
/// The local x stands for `value`, a term over i that goes from one term to another.
struct Move { x: E, value: A, from: E, to: E }
/// top is the highest level in use. flip: all leaves of the tree are under Eq.symm, so the line takes them without it and runs from 1 to 0.
struct Motion { i: V, top: u32, flip: bool, mv: Vec<Move>, steps: u32 }
/// A line is given up after this many steps. A proof that shares its parts can be far larger as a tree.
const LONGEST: u32 = 5000;

impl Tr {
    pub fn in_theorem(&self) -> bool { self.l.split.whole.is_some() }
    /// λ v. b. In the proof of a theorem, λ v. f v is f where antt can infer f's type, which it can't for a constructor.
    pub fn lam(&mut self, v: V, b: A) -> A {
        let o = &self.l.o;
        if let (AN::App(f, x), true) = (o.n(b), self.in_theorem()) {
            if o.n(x) == AN::Var(v) && o.depth(f) < o.vars[v as usize].depth && o.inferable(f) {
                let mut h = f;
                while let AN::App(g, _) | AN::Named(g, ..) = o.n(h) { h = g }
                if !matches!(o.n(h), AN::Global(g, _) if crate::names::is_ctor(o.text(g))) { return f }
            }
        }
        self.l.o.lam(v, b)
    }
    /// And.intro, Iff.intro, Exists.intro, Or.inl or Or.inr at xs, as a proof of p in the shape s.
    fn intro(&mut self, k: Rule, xs: &[E], p: E, s: Sh) -> Option<A> {
        if !self.in_theorem() { return None }
        let ys = self.cx.spine(p).1;
        let (c, known) = (self.cx.head_const(p)?, self.known.clone());
        match (k, self.shape(s)) {
            (Rule::AndI, Shape::El) if c == known.and && ys.len() == 2 => {
                let r = [self.val(ys[0]), self.val(ys[1]), self.check(xs[2], ys[0], EL), self.check(xs[3], ys[1], EL)];
                Some(self.base("∧ᵖ_intro", "", &r))
            }
            (Rule::IffI, Shape::El) if c == known.iff && ys.len() == 2 => {
                let (u, a, b) = (self.sh(Shape::Pi(Some(EL), EL)), self.cx.mk(Pi(ys[0], ys[1])), self.cx.mk(Pi(ys[1], ys[0])));
                let r = [self.val(ys[0]), self.val(ys[1]), self.check(xs[2], a, u), self.check(xs[3], b, u)];
                Some(self.base("↔ᵖ_intro", "", &r))
            }
            (Rule::ExI, Shape::Ex(b)) => {
                let (w, q) = (self.first_arg(xs[2], ys[0]), self.cx.beta(ys[1], &[xs[2]]));
                if !self.soft(xs[0], ys[0]) || !self.has_shape(b, q) { return None }
                let h = self.check(xs[3], q, b);
                let r = self.l.o.tuple(&[w, h]);
                let (t, r) = (self.form_ty(s, p), self.l.o.call("∣◌∣₁", "", &[r]));
                Some(self.l.o.optional(t, r))
            }
            (Rule::ExI, Shape::El) if c == known.exists && ys.len() == 2 => {
                if !self.soft(xs[0], ys[0]) { return None }
                let (w, q) = (self.first_arg(xs[2], ys[0]), self.cx.beta(ys[1], &[xs[2]]));
                let (h, l, a, f) = (self.check(xs[3], q, EL), self.alev(ys[0]), self.ty(ys[0]), self.val(p));
                let AN::App(_, f) = self.l.o.n(f) else { return None };
                Some(self.l.o.call("∃ᵖ_of", &l, &[a, f, w, h]))
            }
            (Rule::Inl | Rule::Inr, Shape::El) if c == known.or && ys.len() == 2 => {
                let (h, a, b) = (self.check(xs[2], ys[(k == Rule::Inr) as usize], EL), self.val(ys[0]), self.val(ys[1]));
                Some(self.l.o.call(if k == Rule::Inl { "∨ᵖ_left" } else { "∨ᵖ_right" }, "", &[a, b, h]))
            }
            _ => None,
        }
    }
    fn rule(&self, e: E) -> Option<(Rule, Vec<E>, Ls)> {
        let Const(c, ls) = self.cx.n(self.cx.head(e)) else { return None };
        let &(k, n) = RULES.get(&c)?;
        let xs = self.cx.spine(e).1;
        (xs.len() == n).then_some((k, xs, ls))
    }
    fn equation(&mut self, p: E) -> Option<[E; 3]> {
        let (f, xs) = self.cx.spine(p);
        (matches!(self.cx.n(f), Const(c, _) if c == self.known.eq) && xs.len() == 3).then(|| [xs[0], xs[1], xs[2]])
    }
    fn mk_eq(&mut self, t: E, a: E, b: E) -> E { let l = self.cx.sort_of(t); let f = self.cx.konst(self.known.eq, &[l]); self.cx.apps(f, &[t, a, b]) }
    fn without_id(&self, mut e: E) -> E {
        loop {
            match self.rule(e) {
                Some((Rule::Id, xs, _)) => e = xs[1],
                Some((Rule::Symm, xs, _)) => match self.rule(xs[3]) { Some((Rule::Symm, ys, _)) => e = ys[3], Some((Rule::Refl | Rule::Rfl, ..)) => e = xs[3], _ => return e },
                _ => return e,
            }
        }
    }
    /// Are all leaves of the tree e under Eq.symm?
    fn reversed(&self, e: E, seen: &mut Set<E>) -> bool {
        let e = self.without_id(e);
        if !seen.insert(e) { return true }
        match self.rule(e) {
            Some((Rule::Arg, xs, _)) => self.reversed(xs[5], seen),
            Some((Rule::Fun, xs, _)) => self.reversed(xs[4], seen),
            Some((Rule::Congr, xs, _)) => self.reversed(xs[6], seen) && self.reversed(xs[7], seen),
            Some((Rule::Imp, xs, _)) => self.reversed(xs[4], seen) && self.reversed(xs[5], seen),
            Some((Rule::ImpL | Rule::ImpR, xs, _)) => self.reversed(xs[3], seen),
            Some((Rule::Refl | Rule::Rfl | Rule::Symm, ..)) => true,
            _ => false,
        }
    }
    fn new_motion(&mut self, es: &[E], flip: bool) -> Motion {
        let top = self.cx.above(es);
        let i = match self.l.dims.get(&top) { Some(&i) => i, None => {
            let i = self.l.o.new_var("i", top * 2);
            self.l.dims.insert(top, i);
            i
        } };
        Motion { i, top, flip, mv: vec![], steps: 0 }
    }
    fn moving_local(&mut self, mo: &mut Motion, t: E, value: A, from: E, to: E) -> E {
        mo.top = (mo.top + 1).max(self.l.o.depth(value) / 2 + 1).max(self.cx.above(&[t, from, to]));
        let tag = self.first_tag(t);
        let x = self.cx.local(mo.top, t, tag);
        mo.mv.push(Move { x, value, from, to });
        x
    }
    fn line_end(&mut self, mv: &[Move], e: E, to: bool) -> E {
        let (xs, ys): (Vec<E>, Vec<E>) = mv.iter().map(|m| (m.x, if to { m.to } else { m.from })).unzip();
        let r = self.cx.subst(e, &xs, &ys);
        self.cx.head_beta(r)
    }
    /// a with the values for the moving locals.
    fn put_values(&mut self, mv: &[Move], a: A) -> A {
        let Some(first) = mv.first() else { return a };
        let by: Map<V, A> = mv.iter().map(|m| (self.v(m.x, false), m.value)).collect();
        self.l.o.subst(a, &by, self.cx.level(first.x) * 2, &mut Map::default())
    }
    /// e proves a = b in t. Gives the Lean term over moving locals that goes from a to b.
    fn along_line(&mut self, mo: &mut Motion, e: E, t: E, a: E, b: E) -> Option<E> {
        deep();
        mo.steps += 1;
        if mo.steps > LONGEST { return None }
        let e = self.without_id(e);
        let sort = |tr: &mut Tr, p: E| tr.cx.infer(p);
        match self.rule(e) {
            Some((Rule::Arg, xs, _)) => { let x = self.along_line(mo, xs[5], xs[0], xs[2], xs[3])?; return Some(self.cx.beta(xs[4], &[x])) }
            Some((Rule::Fun, xs, _)) => { let u = self.cx.infer(xs[2]); let f = self.along_line(mo, xs[4], u, xs[2], xs[3])?; return Some(self.cx.beta(f, &[xs[5]])) }
            Some((Rule::Congr, xs, _)) => {
                let u = self.cx.mk(Pi(xs[0], xs[1]));
                let (f, x) = (self.along_line(mo, xs[6], u, xs[2], xs[3])?, self.along_line(mo, xs[7], xs[0], xs[4], xs[5])?);
                return Some(self.cx.beta(f, &[x]));
            }
            Some((Rule::Refl | Rule::Rfl, xs, _)) => return Some(xs[1]),
            Some((Rule::Imp, xs, _)) => {
                let (u, v) = (sort(self, xs[0]), sort(self, xs[2]));
                let (p, q) = (self.along_line(mo, xs[4], u, xs[0], xs[1])?, self.along_line(mo, xs[5], v, xs[2], xs[3])?);
                return Some(self.cx.mk(Pi(p, q)));
            }
            Some((Rule::ImpL, xs, _)) => { let u = sort(self, xs[0]); let p = self.along_line(mo, xs[3], u, xs[0], xs[1])?; return Some(self.cx.mk(Pi(p, xs[2]))) }
            Some((Rule::ImpR, xs, _)) => { let u = sort(self, xs[1]); let q = self.along_line(mo, xs[3], u, xs[1], xs[2])?; return Some(self.cx.mk(Pi(xs[0], q))) }
            Some((k @ (Rule::Forall | Rule::Funext), xs, _)) if !mo.flip && !self.cx.is_prop(t) => {
                let n = xs.len();
                if let Lam(d, h) = self.cx.n(xs[n - 1]) {
                    if !self.soft(d, xs[0]) { return None }
                    let tag = self.first_tag(d);
                    // y is above the moving locals, so no binder of the λ captures a variable of its argument.
                    let floor = self.cx.local(mo.top, d, tag);
                    let y = self.fresh(xs[n - 1], d, tag, &[&xs[..], &[floor]].concat());
                    let (h, f, g) = (self.cx.inst(h, &[y]), self.cx.beta(xs[n - 3], &[y]), self.cx.beta(xs[n - 2], &[y]));
                    let u = if k == Rule::Funext { self.cx.beta(xs[1], &[y]) } else { sort(self, f) };
                    let mark = mo.mv.len();
                    mo.top = mo.top.max(self.cx.level(y));
                    let body = self.along_line(mo, h, u, f, g)?;
                    let mv = mo.mv.split_off(mark);
                    let r = self.first_arg(body, u);
                    let r = self.put_values(&mv, r);
                    let (v, from, to) = (self.v(y, false), self.line_end(&mv, body, false), self.line_end(&mv, body, true));
                    let (r, fam) = (self.l.o.lam(v, r), self.cx.bind(Pi, &[y], u));
                    let [from, to] = [from, to].map(|x| { let l = self.cx.bind(Lam, &[y], x); let Lam(d, b) = self.cx.n(l) else { unreachable!() }; self.cx.remk(xs[n - 1], Lam(d, b)) });
                    let x = self.moving_local(mo, fam, r, from, to);
                    if k == Rule::Funext { return Some(x) }
                    let z = self.cx.mk(Var(0));
                    let z = self.cx.app(x, z);
                    return Some(self.cx.remk(xs[n - 1], Pi(d, z)));
                }
            }
            _ => {}
        }
        if !mo.flip {
            let (mark, top) = (mo.mv.len(), mo.top);
            if let Some(r) = self.tried(|tr| tr.along_congr(mo, e)) { return Some(r) }
            mo.mv.truncate(mark);
            mo.top = top;
        }
        let (e, a, b) = match self.rule(e) { Some((Rule::Symm, xs, _)) if mo.flip => (xs[3], b, a), _ => (e, a, b) };
        let path = self.sh(Shape::Path);
        let (h, s, p) = self.infer(e);
        let (h, a, b) = match self.equation(p) {
            Some([u, c, d]) if s == path && self.soft(u, t) => (h, c, d),
            _ => { let q = self.mk_eq(t, a, b); (self.coerce(h, s, p, path, q), a, b) }
        };
        let h = if self.l.o.inferable(h) { h } else { let q = self.mk_eq(t, a, b); let u = self.form_ty(path, q); self.l.o.mk(AN::Ann(u, h)) };
        let i = self.l.o.var(mo.i);
        let h = self.l.o.app(h, i);
        Some(if mo.flip { self.moving_local(mo, t, h, b, a) } else { self.moving_local(mo, t, h, a, b) })
    }
    /// The pairs of parameters, if c is a theorem with congr in its name that says L = R, where R is L with other parameters for some of its own.
    fn congruence(&mut self, c: Name, ls: Ls) -> Option<std::rc::Rc<Congr>> {
        if let Some(r) = self.congrs.get(&c) { return r.clone() }
        let r = (|| {
            if !matches!(decl(c).kind, Kind::Thm(_)) || !show(c).contains("congr") || RULES.contains_key(&c) { return None }
            let t = self.cx.const_type(c, ls);
            let (xs, r) = self.cx.open_pis(t, 1, usize::MAX);
            let [t, l, r] = self.equation(r)?;
            let (mut todo, mut pairs, mut own) = (vec![(l, r)], vec![], Set::default());
            while let Some((a, b)) = todo.pop() {
                match (self.cx.n(a), self.cx.n(b)) {
                    (Local(..), Local(..)) => { own.insert(a); if a != b && !pairs.contains(&(a, b)) { pairs.push((a, b)) } }
                    (App(f, x), App(g, y)) | (Lam(f, x), Lam(g, y)) | (Pi(f, x), Pi(g, y)) => todo.extend([(f, g), (x, y)]),
                    (Proj(_, _, x), Proj(_, _, y)) => todo.push((x, y)),
                    _ => if a != b { return None },
                }
            }
            pairs.sort_by_key(|p| self.cx.level(p.0));
            let (us, vs): (Vec<E>, Vec<E>) = pairs.iter().copied().unzip();
            if us.is_empty() || self.cx.subst(l, &us, &vs) != r || self.cx.abstr(t, &us) != t { return None }
            let place = |x: E| xs.iter().position(|&y| y == x).unwrap();
            let mut out = vec![];
            for &(u, v) in &pairs {
                let fixed = own.iter().any(|&w| { let a = self.cx.local_type(w); self.cx.abstr(a, &[u]) != a });
                let by = (0..xs.len()).find(|&j| {
                    let a = self.cx.local_type(xs[j]);
                    let (ys, q) = self.cx.open_pis(a, xs.len() as u32 + 1, usize::MAX);
                    let zs: Vec<E> = ys.iter().copied().filter(|&y| !self.cx.is_proof(y)).collect();
                    self.equation(q).is_some_and(|q| q[1] == self.cx.apps(u, &zs) && q[2] == self.cx.apps(v, &zs))
                });
                out.push((place(u), place(v), by, fixed));
            }
            Some(std::rc::Rc::new(Congr { n: xs.len(), pairs: out }))
        })();
        self.congrs.insert(c, r.clone());
        r
    }
    /// along_line for a theorem that `congruence` accepts, if its premises don't use their own hypotheses.
    fn along_congr(&mut self, mo: &mut Motion, e: E) -> Option<E> {
        let Const(c, ls) = self.cx.n(self.cx.head(e)) else { return None };
        let k = self.congruence(c, ls)?;
        let xs = self.cx.spine(e).1;
        if xs.len() != k.n { return None }
        let mut ys = xs.clone();
        for &(u, v, by, fixed) in &k.pairs {
            let Some(by) = by else { if self.soft(xs[u], xs[v]) { continue } return None };
            let (h, mark, t) = (self.pointwise(xs[by], xs[u], xs[v])?, mo.mv.len(), self.cx.infer(xs[u]));
            ys[u] = self.along_line(mo, h, t, xs[u], xs[v])?;
            if fixed && mo.mv.len() > mark { return None }
        }
        let mut t = self.cx.const_type(c, ls);
        for _ in 0..k.n { let Pi(_, b) = self.cx.n(t) else { unreachable!() }; t = b }
        let App(l, _) = self.cx.n(t) else { unreachable!() };
        let App(_, l) = self.cx.n(l) else { unreachable!() };
        Some(self.cx.inst(l, &ys))
    }
    /// h proves f xs = g xs for all xs, under hypotheses that it doesn't use. Gives a proof of f = g.
    fn pointwise(&mut self, h: E, f: E, g: E) -> Option<E> {
        let t = self.cx.infer(h);
        let Pi(a, _) = self.cx.n(t) else { return Some(h) };
        let Lam(_, b) = self.cx.n(h) else { return None };
        if self.cx.is_prop(a) { return if self.uses(b, 0, &mut Map::default()) == 0 { let b = self.cx.inst(b, &[h]); self.pointwise(b, f, g) } else { None } }
        let l = self.cx.above(&[h, f, g]);
        let x = self.cx.local(l, a, DATA);
        let (b, u, v) = (self.cx.inst(b, &[x]), self.cx.beta(f, &[x]), self.cx.beta(g, &[x]));
        let (r, w) = (self.pointwise(b, u, v)?, self.cx.infer(u));
        let ls = [self.cx.sort_of(a), self.cx.sort_of(w)];
        let (r, w) = (self.cx.bind(Lam, &[x], r), self.cx.bind(Lam, &[x], w));
        let Lam(d, r) = self.cx.n(r) else { unreachable!() };
        let r = self.cx.remk(h, Lam(d, r));
        Some(self.cx.call("funext", &ls, &[a, w, f, g, r]))
    }
    /// Eq.mp or Eq.mpr along a congruence at a connective, as a proof that goes under the connective. x proves the side that is given.
    fn inside(&mut self, back: bool, h: E, x: E) -> Option<E> {
        let (name, other) = if back { ("Eq.mpr", "Eq.mp") } else { ("Eq.mp", "Eq.mpr") };
        let c = self.cx.head_const(h)?;
        let ys = self.cx.spine(h).1;
        let l = self.cx.above(&[h, x]);
        let trivial = back && self.cx.is(x, "True.intro");
        let lam = |tr: &mut Tr, a: E, f: &mut dyn FnMut(&mut Tr, E) -> E| { let y = tr.cx.local(l, a, DATA); let b = f(tr, y); tr.cx.bind(Lam, &[y], b) };
        match (show(c), ys.len()) {
            ("implies_true", 1) if trivial => return Some(self.cx.mk(Lam(ys[0], x))),
            ("not_false_eq_true", 0) if trivial => { let (f, y) = (self.cx.konst(self.known.fals, &[]), self.cx.mk(Var(0))); return Some(self.cx.mk(Lam(f, y))) }
            ("and_self", 1) if back => return Some(self.cx.call("And.intro", &[], &[ys[0], ys[0], x, x])),
            ("eq_false" | "eq_false'", 2) if !back => return Some(self.cx.app(ys[1], x)),
            _ => {}
        }
        let (k, ys, _) = self.rule(h)?;
        let mut x = x;
        if matches!(k, Rule::Arg | Rule::Congr | Rule::Fun) { while let Some(r) = self.rewritten(x) { x = r } }
        let side = |a: E, b: E| if back { a } else { b };
        let part = |tr: &mut Tr, i: usize| match tr.rule(x) { Some((Rule::AndI, zs, _)) => zs[2 + i], _ => { let and = tr.known.and; tr.cx.mk(Proj(and, i as u32, x)) } };
        Some(match k {
            Rule::Forall => { let r = lam(self, ys[0], &mut |tr, y| { let z = [ys[1], ys[2], ys[3], x].map(|f| tr.cx.beta(f, &[y])); tr.mp(name, &z) });
                if let (Lam(..), Lam(d, b)) = (self.cx.n(ys[3]), self.cx.n(r)) { self.cx.remk(ys[3], Lam(d, b)) } else { r } }
            Rule::Imp if self.cx.is_prop(ys[0]) => lam(self, side(ys[0], ys[1]), &mut |tr, y| { let z = tr.mp(other, &[ys[0], ys[1], ys[4], y]); let z = tr.cx.app(x, z); tr.mp(name, &[ys[2], ys[3], ys[5], z]) }),
            Rule::ImpL if self.cx.is_prop(ys[0]) => lam(self, side(ys[0], ys[1]), &mut |tr, y| { let z = tr.mp(other, &[ys[0], ys[1], ys[3], y]); tr.cx.app(x, z) }),
            Rule::Imp if matches!(self.rule(self.without_id(ys[4])), Some((Rule::Refl | Rule::Rfl, ..))) => lam(self, ys[0], &mut |tr, y| { let z = tr.cx.app(x, y); tr.mp(name, &[ys[2], ys[3], ys[5], z]) }),
            Rule::ImpR => lam(self, ys[0], &mut |tr, y| { let z = tr.cx.app(x, y); tr.mp(name, &[ys[1], ys[2], ys[3], z]) }),
            Rule::Arg if matches!(self.cx.n(ys[0]), Sort(_)) => {
                let z = self.cx.local(l, ys[0], DATA);
                let b = self.cx.beta(ys[4], &[z]);
                let (f, zs) = self.cx.spine(b);
                let c = self.cx.head_const(f)?;
                if c == self.known.not && zs == [z] { lam(self, side(ys[2], ys[3]), &mut |tr, y| { let z = tr.mp(other, &[ys[2], ys[3], ys[5], y]); tr.cx.app(x, z) }) }
                else if c == self.known.and && zs.len() == 2 && zs.contains(&z) && zs.iter().any(|&w| self.cx.level(w) < l) {
                    let (i, mut r, mut ps) = ((zs[1] == z) as usize, [part(self, 0), part(self, 1)], [zs[0], zs[1]]);
                    r[i] = self.mp(name, &[ys[2], ys[3], ys[5], r[i]]);
                    ps[i] = side(ys[2], ys[3]);
                    self.cx.call("And.intro", &[], &[ps[0], ps[1], r[0], r[1]])
                } else { return None }
            }
            Rule::Congr | Rule::Fun => {
                let Some((Rule::Arg, zs, _)) = self.rule(self.without_id(ys[if k == Rule::Fun { 4 } else { 6 }])) else { return None };
                if !matches!(self.cx.n(zs[4]), Const(c, _) if c == self.known.and) { return None }
                let (a, mut b) = (part(self, 0), part(self, 1));
                let a = self.mp(name, &[zs[2], zs[3], zs[5], a]);
                let q = if k == Rule::Fun { ys[5] } else { b = self.mp(name, &[ys[4], ys[5], ys[7], b]); side(ys[4], ys[5]) };
                self.cx.call("And.intro", &[], &[side(zs[2], zs[3]), q, a, b])
            }
            _ => return None,
        })
    }
    /// Does the proposition p, as it is written, have the structure of s?
    pub fn has_shape(&mut self, s: Sh, p: E) -> bool {
        let shape = self.shape(s);
        if shape == Shape::El { return true }
        let p = if shape == Shape::Rec { p } else { self.view(p) };
        if let Shape::Pi(d, c) = shape {
            let Pi(a, b) = self.cx.n(p) else { return false };
            if d.is_some() != self.cx.is_prop(a) || d.is_some_and(|d| !self.has_shape(d, a)) { return false }
            let x = self.fresh(p, a, d.map_or(DATA, proof_tag), &[p]);
            let b = self.cx.inst(b, &[x]);
            return self.has_shape(c, b);
        }
        let (f, xs) = self.cx.spine(p);
        let Const(c, _) = self.cx.n(f) else { return false };
        let (k, n) = (self.known.clone(), xs.len());
        match shape {
            Shape::Rec => self.shape_of(p, Style::Native, false) == s,
            Shape::Path => c == k.eq && n == 3,
            Shape::And(a, b) => c == k.and && n == 2 && self.has_shape(a, xs[0]) && self.has_shape(b, xs[1]),
            Shape::Iff(a, b) => c == k.iff && n == 2 && self.has_shape(a, xs[0]) && self.has_shape(b, xs[1]),
            Shape::Or(a, b) => c == k.or && n == 2 && self.has_shape(a, xs[0]) && self.has_shape(b, xs[1]),
            Shape::Not(a) => c == k.not && n == 1 && self.has_shape(a, xs[0]),
            Shape::Ex(b) => c == k.exists && n == 2 && { let tag = self.first_tag(xs[0]); let x = self.fresh(xs[1], xs[0], tag, &xs); let q = self.cx.beta(xs[1], &[x]); self.has_shape(b, q) },
            Shape::True => c == k.tru,
            Shape::False => c == k.fals,
            _ => false,
        }
    }
    /// Eq.mp or Eq.mpr between propositions, Iff.mp or Iff.mpr.
    fn mp(&mut self, name: &str, xs: &[E]) -> E { let z = self.cx.lzero(); let ls: &[L] = if name.starts_with("Eq.") { &[z] } else { &[] }; self.cx.call(name, ls, xs) }
    /// congrArg f h for a predicate f.
    fn congr_arg(&mut self, t: E, a: E, b: E, f: E, h: E) -> E {
        let (l, z) = (self.cx.sort_of(t), self.cx.lzero());
        let (one, prop) = (self.cx.lsucc(z), self.cx.mk(Sort(z)));
        self.cx.call("congrArg", &[l, one], &[t, prop, a, b, f, h])
    }
    /// The same proof, nearer to a coe or shorter.
    fn rewritten(&mut self, e: E) -> Option<E> {
        let (k, xs, _) = self.rule(e)?;
        let along = |tr: &mut Tr, t: E, a: E, b: E, f: E, h: E, m: E| {
            let (p, q, h) = (tr.cx.beta(f, &[a]), tr.cx.beta(f, &[b]), tr.congr_arg(t, a, b, f, h));
            tr.mp("Eq.mp", &[p, q, h, m])
        };
        Some(match k {
            Rule::Ndrec | Rule::Rec | Rule::Subst if self.cx.is_prop(xs[0]) => xs[if k == Rule::Subst { 5 } else { 3 }],
            Rule::OfTrue => { let (t, i) = (self.cx.konst(self.known.tru, &[]), self.cx.call("True.intro", &[], &[])); self.mp("Eq.mpr", &[xs[0], t, xs[1], i]) }
            Rule::Ndrec => along(self, xs[0], xs[1], xs[4], xs[2], xs[5], xs[3]),
            Rule::Subst => along(self, xs[0], xs[2], xs[3], xs[1], xs[4], xs[5]),
            Rule::Rec => {
                let Lam(d, b) = self.cx.n(xs[2]) else { return None };
                let Lam(_, b) = self.cx.n(b) else { return None };
                let l = self.cx.above(&xs);
                let (x, y) = (self.cx.local(l, d, DATA), self.cx.local(l + 1, d, DATA));
                let b = self.cx.inst(b, &[x, y]);
                if self.cx.level(b) > l { return None }
                let f = self.cx.bind(Lam, &[x], b);
                along(self, xs[0], xs[1], xs[4], f, xs[5], xs[3])
            }
            Rule::Trans => {
                let [t, a, b, c, h1, h2] = xs[..] else { unreachable!() };
                let (l, right) = (self.cx.above(&xs), matches!(self.rule(self.without_id(h2)), Some((Rule::Trans, ..))));
                let x = self.cx.local(l, t, DATA);
                let f = if right { self.mk_eq(t, x, c) } else { self.mk_eq(t, a, x) };
                let f = self.cx.bind(Lam, &[x], f);
                if !right { return Some(along(self, t, b, c, f, h2, h1)) }
                let (p, q, h) = (self.cx.beta(f, &[a]), self.cx.beta(f, &[b]), self.congr_arg(t, a, b, f, h1));
                self.mp("Eq.mpr", &[p, q, h, h2])
            }
            Rule::Mpr | Rule::Mp => {
                let (back, h) = (k == Rule::Mpr, self.without_id(xs[2]));
                if let Some(r) = self.inside(back, h, xs[3]) { return Some(r) }
                let (k2, ys, ls) = self.rule(h)?;
                let trivial = self.cx.is(xs[3], "True.intro");
                match k2 {
                    Rule::Trans if back => { let r = self.mp("Eq.mpr", &[ys[2], xs[1], ys[5], xs[3]]); self.mp("Eq.mpr", &[xs[0], ys[2], ys[4], r]) }
                    Rule::Trans => { let r = self.mp("Eq.mp", &[xs[0], ys[2], ys[4], xs[3]]); self.mp("Eq.mp", &[ys[2], xs[1], ys[5], r]) }
                    Rule::Symm => self.mp(if back { "Eq.mp" } else { "Eq.mpr" }, &[xs[1], xs[0], ys[3], xs[3]]),
                    Rule::Propext => self.mp(if back { "Iff.mpr" } else { "Iff.mp" }, &[ys[0], ys[1], ys[2], xs[3]]),
                    Rule::EqSelf if back && trivial => { let ls = self.cx.ls(ls); self.cx.call("Eq.refl", &ls, &ys) }
                    Rule::EqTrue if back && trivial => ys[1],
                    Rule::Refl | Rule::Rfl => xs[3],
                    _ => return None,
                }
            }
            _ => return None,
        })
    }
    /// f, with its trace dropped if it gives None.
    pub fn tried<R>(&mut self, f: impl FnOnce(&mut Tr) -> Option<R>) -> Option<R> {
        let m = self.cx.mark();
        let r = f(self);
        if r.is_none() { self.cx.drop_to(m) }
        r
    }
    /// Eq.mp or Eq.mpr as a coe, with its shape and what it proves. It has the wanted shape if the line has it and ends at the wanted proposition.
    fn transport(&mut self, k: Rule, xs: &[E], want: Option<(Sh, E)>) -> Option<(A, Sh, E)> {
        let flip = self.reversed(xs[2], &mut Set::default());
        let mut mo = self.new_motion(xs, flip);
        let prop = self.cx.infer(xs[0]);
        let t = self.along_line(&mut mo, xs[2], prop, xs[0], xs[1])?;
        if let (true, Some((s, p))) = (mo.mv.is_empty(), want) { if self.soft(t, p) { return Some((self.check(xs[3], p, s), s, p)) } }
        let (src, dst) = (self.line_end(&mo.mv, t, k == Rule::Mpr), self.line_end(&mo.mv, t, k == Rule::Mp));
        if let Some(r) = self.tried(|tr| tr.line_alone(&mo, (k == Rule::Mpr) != mo.flip, t, xs[3], src, dst, want)) { return Some(r) }
        let s = match want {
            Some((s, p)) => if s != EL && self.has_shape(s, t) && self.same_form(s, dst, p) { s } else { EL },
            None => self.shape_of(t, Style::Native, false),
        };
        let fam = self.form_ty(s, t);
        let fam = self.put_values(&mo.mv, fam);
        let b = self.check(xs[3], src, s);
        let r = ((k == Rule::Mpr) != mo.flip) as u8;
        let (r, q) = (self.l.o.mk(AN::Dim(r)), self.l.o.mk(AN::Dim(1 - r)));
        let l = self.l.o.list(&[r, q, fam, b]);
        Some((self.l.o.mk(AN::Coe(mo.i, l)), s, dst))
    }
    /// rfl, carried along an equation t of which one side moves, is the line of that side. back: it is carried from 1 to 0.
    fn line_alone(&mut self, mo: &Motion, back: bool, t: E, b: E, src: E, dst: E, want: Option<(Sh, E)>) -> Option<(A, Sh, E)> {
        if !matches!(self.rule(self.without_id(b)), Some((Rule::Refl | Rule::Rfl, ..))) { return None }
        let ([u, l, r], [_, x, y], low) = (self.equation(t)?, self.equation(src)?, self.cx.level(mo.mv.first()?.x));
        let (side, other, path) = (if back { l } else { r }, if back { r } else { l }, self.sh(Shape::Path));
        if self.cx.level(u) >= low || self.cx.level(other) >= low || !self.soft(x, y) { return None }
        if let Some((s, p)) = want { if s == path && !self.same_form(s, dst, p) { return None } }
        let r = self.first_arg(side, u);
        let r = self.put_values(&mo.mv, r);
        let r = self.lam(mo.i, r);
        (want.is_some() || self.l.o.inferable(r)).then_some((r, path, dst))
    }
    /// Eq.rec with a motive f that names the proof h of a = b, as a coe.
    fn transport_proof(&mut self, [t, a, f, m, b, h]: [E; 6], want: Option<(Sh, E)>) -> Option<(A, Sh, E)> {
        let mut mo = self.new_motion(&[t, a, f, m, b, h], false);
        let (path, q, l) = (self.sh(Shape::Path), self.mk_eq(t, a, b), self.cx.sort_of(t));
        let p = self.check(h, q, path);
        let (p, i) = (self.named_term(p, path, q, |_, p| p), self.l.o.var(mo.i));
        let at = self.l.o.app(p, i);
        let x = self.moving_local(&mut mo, t, at, a, b);
        let (lev, u, v, w) = self.ends(&[t, a, b]);
        let (along, q, refl) = (self.l.o.call("eq-along", &lev, &[u, v, w, p, i]), self.mk_eq(t, a, x), self.cx.call("Eq.refl", &[l], &[t, a]));
        let y = self.moving_local(&mut mo, q, along, refl, h);
        let fam = self.cx.beta(f, &[x, y]);
        let (src, dst) = (self.line_end(&mo.mv, fam, false), self.line_end(&mo.mv, fam, true));
        let s = match want {
            Some((s, p)) => if s != EL && self.has_shape(s, fam) && self.same_form(s, dst, p) { s } else { EL },
            None => self.shape_of(fam, Style::Native, false),
        };
        let fam = self.form_ty(s, fam);
        let (fam, m) = (self.put_values(&mo.mv, fam), self.check(m, src, s));
        let (r, q) = (self.l.o.mk(AN::Dim(0)), self.l.o.mk(AN::Dim(1)));
        let l = self.l.o.list(&[r, q, fam, m]);
        Some((self.l.o.mk(AN::Coe(mo.i, l)), s, dst))
    }
    /// Tr::check by a rule, if one applies.
    pub fn line_check(&mut self, e: E, p: E, s: Sh) -> Option<A> {
        if OFF.get() { return None }
        if let Some(r) = self.case_rewritten(e) { return Some(self.check(r, p, s)) }
        if let Some(r) = self.tried(|tr| tr.case_check(e, p, s)) { return Some(r) }
        if let Some(&(Rule::Ndrec | Rule::Rec | Rule::Subst | Rule::Mp | Rule::Mpr, n)) = self.cx.head_const(e).and_then(|c| RULES.get(&c)) {
            let (f, xs) = self.cx.spine(e);
            if xs.len() > n { let f = self.cx.apps(f, &xs[..n]); if let Some(r) = self.rewritten(f) { let r = self.cx.apps(r, &xs[n..]); return Some(self.check(r, p, s)) } }
        }
        if let Const(c, ls) = self.cx.n(self.cx.head(e)) {
            if self.congruence(c, ls).is_some_and(|k| k.n == self.cx.head_n(e).1) {
                let (path, mut mo) = (self.sh(Shape::Path), self.new_motion(&[e, p], false));
                if let (Some([u, a, b]), true) = (self.equation(p), s == EL || s == path) {
                    let m = self.cx.mark();
                    let fits = self.along_congr(&mut mo, e).is_some();
                    self.cx.drop_to(m);
                    if let Some(r) = if fits { self.line_path(e, p, u, a, b) } else { None } { return Some(if s == EL { self.to_el(r, path, p) } else { r }) }
                }
            }
        }
        let (k, xs, _) = self.rule(e)?;
        if k == Rule::Id {
            if xs[0] == p { return Some(self.check(xs[1], p, s)) }
            if !self.in_theorem() || !self.has_shape(s, xs[0]) { return None }
            return self.tried(|tr| (tr.near(xs[0], p) && tr.same_form(s, xs[0], p)).then(|| tr.check(xs[1], xs[0], s)))
        }
        if let Some(r) = self.rewritten(e) { return Some(self.check(r, p, s)) }
        match k {
            Rule::Rec => {
                let (t, s1, p1) = self.tried(|tr| tr.transport_proof(xs[..].try_into().unwrap(), Some((s, p))))?;
                Some(if s1 == s && s != EL { t } else { self.coerce(t, s1, p1, s, p) })
            }
            Rule::AndI | Rule::ExI | Rule::Inl | Rule::Inr | Rule::IffI => self.tried(|tr| tr.intro(k, &xs, p, s)).or_else(|| {
                if !matches!(self.shape(s), Shape::El | Shape::Rec) { return None }
                let q = self.cx.infer(e);
                let r = self.tried(|tr| tr.intro(k, &xs, q, EL))?;
                Some(self.coerce(r, EL, q, s, p))
            }),
            Rule::Mp | Rule::Mpr => {
                let (t, s1, p1) = self.tried(|tr| tr.transport(k, &xs, Some((s, p))))?;
                Some(if s1 == s && s != EL { t } else { self.coerce(t, s1, p1, s, p) })
            }
            Rule::Arg | Rule::Fun | Rule::Congr | Rule::Imp | Rule::ImpL | Rule::ImpR | Rule::Forall | Rule::Funext | Rule::Refl | Rule::Rfl => {
                let [u, a, b] = self.equation(p)?;
                let path = self.sh(Shape::Path);
                if s == EL { let r = self.check(e, p, path); return Some(self.to_el(r, path, p)) }
                if s != path { return None }
                self.line_path(e, p, u, a, b)
            }
            _ => None,
        }
    }
    /// The tree e as λ i. t. It proves p, which is a = b in u.
    fn line_path(&mut self, e: E, p: E, u: E, a: E, b: E) -> Option<A> {
        self.tried(|tr| {
            let mut mo = tr.new_motion(&[e, p], false);
            let t = tr.along_line(&mut mo, e, u, a, b)?;
            let (from, to, w) = (tr.line_end(&mo.mv, t, false), tr.line_end(&mo.mv, t, true), tr.cx.infer(t));
            if !(tr.soft(w, u) && tr.soft(from, a) && tr.soft(to, b)) { return None }
            let r = tr.first_arg(t, u);
            let r = tr.put_values(&mo.mv, r);
            Some(tr.l.o.lam(mo.i, r))
        })
    }
    /// Tr::infer by a rule, if one applies.
    pub fn line_infer(&mut self, e: E) -> Option<(A, Sh, E)> {
        if OFF.get() { return None }
        if let Some(r) = self.case_rewritten(e) { return Some(self.infer(r)) }
        if let Some(r) = self.case_infer(e) { return Some(r) }
        if let Some(&(Rule::Ndrec | Rule::Rec | Rule::Subst | Rule::Mp | Rule::Mpr, n)) = self.cx.head_const(e).and_then(|c| RULES.get(&c)) {
            let (f, xs) = self.cx.spine(e);
            if xs.len() > n {
                let f = self.cx.apps(f, &xs[..n]);
                if let Some(r) = self.rewritten(f) { let r = self.cx.apps(r, &xs[n..]); return Some(self.infer(r)) }
                let (t, s, p) = self.infer(f); return Some(self.apply_proof(t, s, p, &xs[n..]))
            }
        }
        let (k, xs, _) = self.rule(e)?;
        if let Some(r) = self.rewritten(e) { return Some(self.infer(r)) }
        if k == Rule::Rec { return self.tried(|tr| tr.transport_proof(xs[..].try_into().unwrap(), None)) }
        if matches!(k, Rule::Mp | Rule::Mpr) { self.tried(|tr| tr.transport(k, &xs, None)) } else { None }
    }
}
