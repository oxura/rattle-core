// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Twins. The twin c.nat of a definition c computes by antt's native operations on ℕ, which are fast on numerals of any size and stuck
//! on all other terms. env.rs declares the twins. This file makes their types and values for the kernel, and moves terms onto twins
//! for paths.rs, which does that where Lean computes on large numerals.
use crate::env::*;
use crate::kernel::*;
use crate::term::N::*;
use crate::term::*;
use crate::util::*;

/// The base has the twins of these. kernel.rs pairs them with its operations in this order.
pub const OPS: [&str; 8] = ["Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.shiftLeft", "Nat.shiftRight", "Nat.beq", "Nat.ble"];
#[derive(Default)]
pub struct Memo {
    reaches: Map<E, bool>, images: Map<(E, E), bool>, usable: Map<(Name, Ls), bool>,
    /// The results of onto_twins, by term and inline.
    done: Map<(E, bool), E>,
    /// An open head that has no twin, and the function over twins that stands for it.
    pub heads: Set<(E, E)>,
    /// Such a function is being made: open heads are unfolded in place.
    inline: bool,
    /// In twin_term: the definitions that may move or unfold, and the results for this set.
    only: Option<Set<Name>>, done_only: Map<(E, bool), E>,
}

impl Cx {
    /// Runs f in mode 0, with eager and minimize off, and drops its trace.
    fn twin_quiet(&mut self, f: impl FnOnce(&mut Cx) -> E) -> E {
        let old = (self.mark(), std::mem::take(&mut self.k.eager), std::mem::take(&mut self.k.minimize));
        let r = self.in_mode(0, f);
        self.drop_to(old.0);
        (self.k.eager, self.k.minimize) = (old.1, old.2);
        r
    }
    /// The statement c = c.nat, or its proof by Eq.refl.
    pub(crate) fn twin_eq(&mut self, c: Name, ls: Ls, statement: bool) -> E {
        let t = self.const_type(c, ls);
        let (u, a, b) = (self.sort_of(t), self.mk(Const(c, ls)), self.mk(Const(env().twin[&c].0, ls)));
        if statement { self.call("Eq", &[u], &[t, a, b]) } else { self.call("Eq.refl", &[u], &[t, a]) }
    }
    /// The value of c.nat, which is c's value over twins. For one of OPS, whose twin the base defines, it is c itself.
    pub(crate) fn twin_value(&mut self, c: Name, ls: Ls) -> E {
        let f = self.mk(Const(c, ls));
        if ci(c).op.by_clauses() { return f }
        let (only, inline) = (self.k.twins.only.take(), std::mem::take(&mut self.k.twins.inline));
        let r = self.twin_quiet(|cx| { let (v, t) = (cx.value(f).0, cx.const_type(c, ls)); cx.onto_twins_at(v, t) });
        (self.k.twins.only, self.k.twins.inline) = (only, inline);
        r
    }
    /// The body v of c, over twins if c's name ends in _cert: a check that proofs by reflection run on closed terms.
    pub(crate) fn checks_natively(&mut self, c: Name, ls: Ls, v: E) -> E {
        if !show(c).ends_with("_cert") || !env().modules[decl(c).module as usize].name.starts_with("Init.") || !env().twin.contains_key(&c) { return v }
        let (only, inline, mode) = (self.k.twins.only.take(), std::mem::take(&mut self.k.twins.inline), self.k.mode);
        let r = self.twin_quiet(|cx| {
            let t = cx.const_type(c, ls);
            let (w, m) = (cx.onto_twins_at(v, t), cx.mark());
            if attempt(|| { cx.check_against(w, t); let t = cx.take(m); !cx.is_hard(t) }).unwrap_or(false) { w } else { v }
        });
        (self.k.twins.only, self.k.twins.inline, self.k.mode) = (only, inline, mode);
        if r != v { crate::decast::note(c, "body: native arithmetic") }
        r
    }
    /// e over the twins of the definitions that the trace t unfolds.
    pub fn twin_term(&mut self, e: E, t: T) -> E {
        self.k.twins.only = Some(self.needs(t).unfold.iter().filter_map(|&c| self.head_const(c)).collect());
        self.k.twins.done_only.clear();
        let r = attempt(|| self.twin_quiet(|c| c.onto_twins(e)));
        (self.k.twins.only, self.k.twins.inline) = (None, false);
        r.unwrap_or_else(|f| std::panic::resume_unwind(Box::new(f)))
    }
    fn wanted(&self, c: Name) -> bool { self.k.twins.only.as_ref().is_none_or(|o| o.contains(&c)) }
    fn unfolds_in_place(&self, c: Name) -> bool {
        ci(c).kind == CK::Def && ci(c).marked && ci(c).op == Op::None && self.wanted(c) && !env().twin.contains_key(&c)
    }
    /// e with the original for each twin.
    fn untwin(&mut self, e: E) -> E {
        fn go(c: &mut Cx, e: E, seen: &mut Map<E, E>) -> E {
            if let Const(k, ls) = c.n(e) { return match env().twinned.get(&k) { Some(&o) if ci(k).kind == CK::Def => c.mk(Const(o, ls)), _ => e } }
            if let Some(&r) = seen.get(&e) { return r }
            let n = c.n(e).map(|x, _| go(c, x, seen));
            let r = c.remk(e, n);
            seen.insert(e, r);
            r
        }
        go(self, e, &mut Map::default())
    }
    /// Whether e names a definition that leads to one of OPS.
    fn reaches(&mut self, e: E) -> bool {
        match self.n(e) {
            Const(c, _) => env().reach[c as usize],
            App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..) => {
                if let Some(&r) = self.k.twins.reaches.get(&e) { return r }
                let mut r = false;
                self.n(e).map(|x, _| { r = r || self.reaches(x); x });
                self.k.twins.reaches.insert(e, r);
                r
            }
            _ => false,
        }
    }
    /// Whether e is a type or a family of types, and not of propositions.
    fn is_type_family(&mut self, e: E) -> bool {
        let mut t = self.infer(e);
        loop {
            t = self.whnf(t);
            match self.n(t) {
                Sort(l) => return !self.is_zero(l),
                Pi(a, b) => { let x = self.local(self.level(t) + 1, a, 0); t = self.kinst(b, &[x]) }
                _ => return false,
            }
        }
    }
    fn soft_eq(&mut self, a: E, b: E) -> bool { a == b || self.bounded(200_000, |c| c.in_mode(SOFT, |c| c.deq(a, b))) == Some(true) }
    /// The twin of c, if c is one of OPS, or if the twin's value differs from c's and checks with no hard step.
    fn twin_const(&mut self, c: Name, ls: Ls) -> Option<E> {
        if !self.wanted(c) { return None }
        let t = self.mk(Const(env().twin.get(&c)?.0, ls));
        if ci(c).op.by_clauses() { return Some(t) }
        let usable = match self.k.twins.usable.get(&(c, ls)) { Some(&m) => m, None => {
            let (f, v) = (self.mk(Const(c, ls)), self.value(t).0);
            let (ty, old) = (self.const_type(c, ls), self.mark());
            let m = self.value(f).0 != v && attempt(|| { self.check_against(v, ty); let t = self.take(old); !self.is_hard(t) }).unwrap_or(false);
            self.drop_to(old);
            self.k.mode = 0;
            self.k.twins.usable.insert((c, ls), m);
            m
        } };
        usable.then_some(t)
    }
    /// x as a constructor's application, by unfolding open definitions that have no twin.
    fn as_ctor_app(&mut self, mut x: E) -> Option<E> {
        loop {
            x = self.whc(x, true);
            let h = self.head(x);
            match self.n(h) {
                Const(c, _) if ci(c).kind == CK::Ctor => return Some(x),
                Const(c, _) if self.unfolds_in_place(c) => x = self.unfold(x, h),
                Proj(_, i, y) => { let y = self.as_ctor_app(y)?; let f = self.field_of(y, i)?; let xs = self.spine(x).1; x = self.kbeta(f, &xs) }
                _ => return None,
            }
        }
    }
    /// e over twins. Proofs and types stay as they are.
    fn onto_twins(&mut self, e: E) -> E {
        if !self.reaches(e) { return e }
        let (only, key) = (self.k.twins.only.is_some(), (e, self.k.twins.inline));
        if let Some(&r) = if only { &self.k.twins.done_only } else { &self.k.twins.done }.get(&key) { return r }
        deep();
        let r = if self.is_proof(e) || self.is_type_family(e) { e } else { self.onto_twins_new(e) };
        if only { &mut self.k.twins.done_only } else { &mut self.k.twins.done }.insert(key, r);
        r
    }
    /// Whether s is t with twins for some constants, and with functions over twins for some open heads.
    pub fn twin_image(&mut self, t: E, s: E) -> bool {
        if t == s || self.k.twins.heads.contains(&(t, s)) { return true }
        if let Some(&r) = self.k.twins.images.get(&(t, s)) { return r }
        let r = match (self.n(t), self.n(s)) {
            (Const(c, l), Const(d, k)) => l == k && env().twinned.get(&d) == Some(&c),
            (Lam(a, b), Lam(c, d)) | (Pi(a, b), Pi(c, d)) => self.twin_image(a, c) && self.twin_image(b, d),
            (Let(a, v, b), Let(c, u, d)) => self.twin_image(a, c) && self.twin_image(v, u) && self.twin_image(b, d),
            (Proj(_, i, x), Proj(_, j, y)) => i == j && self.twin_image(x, y),
            (App(f, x), App(g, y)) => self.twin_image(x, y) && self.twin_image(f, g),
            _ => false,
        };
        self.k.twins.images.insert((t, s), r);
        r
    }
    /// The function over twins for the open head f, whose unfolding is u.
    fn twin_head(&mut self, f: E, u: E) -> E {
        self.k.twins.inline = true;
        let mut g = self.onto_twins(u);
        self.k.twins.inline = false;
        if !self.has_twin(g) { return f }
        // η-contraction
        loop {
            let (mut n, mut b) = (0, g);
            while let Lam(_, r) = self.n(b) { n += 1; b = r }
            let mut k = 0;
            while let (App(h, x), true) = (self.n(b), k < n) { if self.n(x) != Var(k) { break } b = h; k += 1 }
            if k == n && n > 0 && self.loose(b) == 0 { g = b } else { break }
        }
        self.k.twins.heads.insert((f, g));
        self.k.twins.images.clear();
        g
    }
    fn onto_twins_new(&mut self, e: E) -> E {
        let level = self.level(e) + 1;
        match self.n(e) {
            Lam(a, b) | Pi(a, b) => {
                let a = if matches!(self.n(e), Pi(..)) { self.onto_twins(a) } else { a };
                let x = self.local(level, a, 0);
                let b = self.kinst(b, &[x]);
                let b = self.onto_twins(b);
                let b = self.abstr(b, &[x]);
                self.remk(e, if let Lam(..) = self.n(e) { Lam(a, b) } else { Pi(a, b) })
            }
            Let(a, v, b) => {
                let v = self.onto_twins_at(v, a);
                let x = self.let_local(level, a, v, 0);
                let b = self.kinst(b, &[x]);
                let b = self.onto_twins(b);
                let b = self.abstr(b, &[x]);
                self.remk(e, Let(a, v, b))
            }
            _ => {
                let (h, mut xs) = self.spine(e);
                let inline = self.k.twins.inline;
                let f = match self.n(h) {
                    Const(c, ls) => match self.twin_const(c, ls) {
                        Some(t) => t,
                        None => {
                            let d = decl(c);
                            // A decision stays as the head, and its arguments move one by one, unless all is unfolded in place.
                            let decides = show(c) == "Decidable.decide" || d.instance && {
                                let t = self.infer(e);
                                let mut t = self.whnf(t);
                                while let Pi(_, r) = self.n(t) { t = r }
                                self.is(t, "Decidable")
                            };
                            if self.unfolds_in_place(c) && (inline || !decides) && !d.matcher && !d.aux_rec && !d.no_confusion
                                && (env().reach[c as usize] || d.instance || d.proj.is_some_and(|p| p.class && p.params < xs.len() && self.reaches(xs[p.params]))) {
                                if inline { let u = self.unfold(e, h); return self.onto_twins(u) }
                                // The head takes in k arguments: all of an instance's, a projection's up to the structure, else the leading types and instances.
                                let k = if d.instance { xs.len() } else if let Some(p) = d.proj { xs.len().min(p.params + 1) } else {
                                    xs.iter().position(|&x| { let t = self.infer(x); !self.is_type_family(x) && !self.head_const(t).is_some_and(|k| decl(k).class) }).unwrap_or(xs.len())
                                };
                                let f = self.apps(h, &xs[..k]);
                                let u = self.unfold(f, h);
                                xs.drain(..k);
                                self.twin_head(f, u)
                            } else { h }
                        }
                    },
                    Proj(s, i, x) => {
                        if let Some(f) = (inline || show(s) != "Decidable").then(|| self.as_ctor_app(x)).flatten().and_then(|w| self.field_of(w, i)) {
                            if inline { let u = self.kbeta(f, &xs); return self.onto_twins(u) }
                            self.twin_head(h, f)
                        } else { let x = self.onto_twins(x); self.mk(Proj(s, i, x)) }
                    }
                    Lam(..) if inline => { let u = self.kbeta(h, &xs); return self.onto_twins(u) }
                    _ => self.onto_twins(h),
                };
                let (mut t, mut j, mut ys) = (self.infer(f), 0, vec![]);
                for (i, &x) in xs.iter().enumerate() {
                    let (d, b) = if let Pi(d, b) = self.n(t) { (d, b) } else { t = self.kinst(t, &ys[j..i]); j = i; self.ensure_pi(t) };
                    let d = self.kinst(d, &ys[j..i]);
                    let y = self.onto_twins_at(x, d);
                    ys.push(y);
                    t = b
                }
                self.apps(f, &ys)
            }
        }
    }
    /// x over twins, as a term of the type d.
    fn onto_twins_at(&mut self, x: E, d: E) -> E {
        if self.is_proof(x) { return x }
        if let Lam(a, b) = self.n(x) {
            let w = self.whnf(d);
            if let (Pi(a2, b2), true) = (self.n(w), (self.reaches(x) || self.has_twin(w)) && !self.is_type_family(x)) {
                let a2 = if self.soft_eq(a, a2) { a } else { a2 };
                let y = self.local(self.level(x).max(self.level(w)) + 1, a2, 0);
                let z = self.fit_twin(y, a2, a);
                let (b, b2) = (self.kinst(b, &[z]), self.kinst(b2, &[y]));
                let b = self.onto_twins_at(b, b2);
                let b = self.abstr(b, &[y]);
                return self.remk(x, Lam(a2, b));
            }
        }
        let y = self.onto_twins(x);
        if y == x && !self.has_twin(d) { return x }
        let t = self.infer(y);
        if self.k.twins.only.is_some() && !self.soft_eq(t, d) { let t = self.infer(x); if self.soft_eq(t, d) { return x } }
        self.fit_twin(y, t, d)
    }
    fn has_twin(&mut self, e: E) -> bool { self.untwin(e) != e }
    /// x : t as a term of the type d, which differs from t by twins. It goes by η for functions and structures.
    fn fit_twin(&mut self, x: E, t: E, d: E) -> E {
        if self.is_proof(x) || self.soft_eq(t, d) { return x }
        let (t, w) = (self.whnf(t), self.whnf(d));
        if let (Pi(a, b), Pi(a2, b2)) = (self.n(t), self.n(w)) {
            let y = self.local(self.above(&[x, t, w]), a2, 0);
            let z = self.fit_twin(y, a2, a);
            let (r, b, b2) = (self.kbeta(x, &[z]), self.kinst(b, &[z]), self.kinst(b2, &[y]));
            let r = self.fit_twin(r, b, b2);
            let r = self.abstr(r, &[y]);
            return self.remk(w, Lam(a2, r));
        }
        let (h, mut xs) = self.spine(w);
        let Const(s, ls) = self.n(h) else { return x };
        let Kind::Ind(ind) = &decl(s).kind else { return x };
        if !ci(s).eta || self.head_const(t) != Some(s) { return x }
        let f = self.mk(Const(ind.ctors[0], ls));
        let mut ct = self.infer(f);
        for _ in 0..ind.params { let Pi(_, b) = self.n(ct) else { unreachable!() }; ct = b }
        let mut i = 0;
        while let Pi(a, b) = self.n(ct) {
            let p = match self.field_of(x, i) { Some(p) => p, None => self.mk(Proj(s, i, x)) };
            let (a, pt) = (self.kinst(a, &xs), self.infer(p));
            let p = self.fit_twin(p, pt, a);
            xs.push(p);
            ct = b; i += 1
        }
        self.apps(f, &xs)
    }
}
