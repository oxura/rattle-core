// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closed rationals, where Rat is the quotient of antt's library: what antt computes under the handle TrBase.Rat.computes is a soft step.
use crate::big::Big;
use crate::env::*;
use crate::kernel::*;
use crate::term::{N::*, *};

/// Whether it is below 0, the numerator's size, and the denominator; in lowest terms.
type Q = (bool, Big, Big);
fn lowest(neg: bool, n: Big, d: Big) -> Q { let g = n.gcd(&d); (neg && !n.is_zero(), n.divmod(&g).0, d.divmod(&g).0) }
fn add(a: &Q, b: &Q) -> Q {
    let (x, y, d) = (a.1.mul(&b.2), b.1.mul(&a.2), a.2.mul(&b.2));
    if a.0 == b.0 { lowest(a.0, x.add(&y), d) } else if y.le(&x) { lowest(a.0, x.sub(&y), d) } else { lowest(b.0, y.sub(&x), d) }
}
fn le(a: &Q, b: &Q) -> bool { if a.0 != b.0 { a.0 } else if a.0 { b.1.mul(&a.2).le(&a.1.mul(&b.2)) } else { a.1.mul(&b.2).le(&b.1.mul(&a.2)) } }

impl Cx {
    fn int_lit(&mut self, neg: bool, n: &Big) -> E {
        let n = self.nat(if neg { n.pred().unwrap() } else { n.clone() });
        self.call(if neg { "Int.negSucc" } else { "Int.ofNat" }, &[], &[n])
    }
    fn int_val(&mut self, e: E) -> Option<(bool, Big)> {
        let w = self.whnf(e);
        let App(_, a) = self.n(w) else { return None };
        let neg = self.is(w, "Int.negSucc");
        if !neg && !self.is(w, "Int.ofNat") { return None }
        let n = self.nat_val(a)?;
        Some((neg, if neg { n.add(&Big::of(1)) } else { n }))
    }
    fn rat_val(&mut self, e: E) -> Option<Q> {
        let w = self.whnf(e);
        if let Some(&(r, t)) = self.side().get(&(16, w)) {
            let App(z, d) = self.n(r) else { return None };
            self.push(t);
            let (z, d) = (self.int_val(z)?, self.nat_val(d)?);
            return Some((z.0, z.1, d));
        }
        let m = self.mark();
        let r = self.rat_op(w);
        let t = self.squash(m);
        let kept = match &r { Some(q) => { let (z, d) = (self.int_lit(q.0, &q.1), self.nat(q.2.clone())); self.app(z, d) } None => self.nat(Big::of(0)) };
        self.side().insert((16, w), (kept, t));
        r
    }
    fn rat_op(&mut self, w: E) -> Option<Q> {
        let xs = self.args(w).1;
        Some(match (show(self.head_const(w)?), xs.len()) {
            ("Rat.mk'", 4) | ("Rat.normalize", 3) | ("mkRat", 2) => {
                let (z, d) = (self.int_val(xs[0])?, self.nat_val(xs[1])?);
                if d.is_zero() { (false, d, Big::of(1)) } else { lowest(z.0, z.1, d) }
            }
            ("Rat.neg", 1) => { let a = self.rat_val(xs[0])?; (!a.0 && !a.1.is_zero(), a.1, a.2) }
            ("Rat.inv", 1) => { let a = self.rat_val(xs[0])?; if a.1.is_zero() { a } else { (a.0, a.2, a.1) } }
            ("Rat.pow", 2) => { let (a, n) = (self.rat_val(xs[0])?, self.nat_val(xs[1])?.small().filter(|&n| n <= 1000)?); (a.0 && n % 2 == 1, a.1.pow(n), a.2.pow(n)) }
            (op @ ("Rat.add" | "Rat.mul" | "TrBase.Rat.min" | "TrBase.Rat.max"), 2) => {
                let (a, b) = (self.rat_val(xs[0])?, self.rat_val(xs[1])?);
                match op {
                    "Rat.add" => add(&a, &b),
                    "Rat.mul" => lowest(a.0 != b.0, a.1.mul(&b.1), a.2.mul(&b.2)),
                    _ => if le(&a, &b) == op.ends_with("min") { a } else { b },
                }
            }
            _ => return None,
        })
    }
    /// num, den, floor, ceil or a comparison at closed rationals; and a natural number as its fraction.
    pub(crate) fn rat_step(&mut self, e: E, c: Name) -> Option<E> {
        let (op, xs) = (show(c), self.args(e).1);
        let n = match op { "Rat.num" | "Rat.den" | "Rat.floor" | "Rat.ceil" | "TrBase.Rat.nat" => 1, "Rat.blt" | "TrBase.Rat.ble" => 2, _ => return None };
        let handle = named("TrBase.Rat.computes");
        if xs.len() != n || self.k.mode & LESS != 0 && !self.may_unfold(handle) { return None }
        let m = self.mark();
        let r = if op == "TrBase.Rat.nat" { self.sides(env().laws[&c].thm, &xs).1 } else {
            if self.level(e) > 0 && !self.k.eager { return None }
            let mode = self.k.mode & LESS | SOFT;
            let Some(Some(v)) = self.bounded(1_000_000, |c| c.in_mode(mode, |c| xs.iter().map(|&x| c.rat_val(x)).collect::<Option<Vec<Q>>>())) else { self.drop_to(m); return None };
            match op {
                "Rat.num" => self.int_lit(v[0].0, &v[0].1),
                "Rat.den" => self.nat(v[0].2.clone()),
                "Rat.floor" | "Rat.ceil" => {
                    let (q, r) = v[0].1.divmod(&v[0].2);
                    let q = if !r.is_zero() && v[0].0 == (op == "Rat.floor") { q.add(&Big::of(1)) } else { q };
                    self.int_lit(v[0].0 && !q.is_zero(), &q)
                }
                _ => self.const0(if (op == "Rat.blt" && !le(&v[1], &v[0])) || (op != "Rat.blt" && le(&v[0], &v[1])) { known().tt } else { known().ff }),
            }
        };
        let h = self.const0(handle);
        let t = self.unfold_trace(h);
        self.push(t);
        Some(r)
    }
}
