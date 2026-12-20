// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The presentation of a constant: its telescope, and the shapes of proofs.
use crate::env::*;
use crate::level::{self, ItemId, Use};
use crate::names::names;
use crate::out::Mode;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::{Arc, LazyLock, Mutex, OnceLock, RwLock};

pub type Sh = u32;
/// The outer structure of a proof's AnTT type. It goes with a Lean proposition that has this structure as written (see Tr::view).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Shape {
    El,
    /// the record of the head constant
    Rec,
    /// the domain's shape if it is a proof
    Pi(Option<Sh>, Sh),
    Path,
    And(Sh, Sh), Iff(Sh, Sh), Or(Sh, Sh), Not(Sh),
    /// the body's; a bound proof is El
    Ex(Sh),
    True, False,
    /// a parameter that is a type (level::plain), at its arguments
    Var,
}
pub const EL: Sh = 0;
static SHAPES: LazyLock<RwLock<(Vec<Shape>, Map<Shape, Sh>)>> = LazyLock::new(|| {
    let mut m = Map::default();
    m.insert(Shape::El, 0);
    RwLock::new((vec![Shape::El], m))
});
#[derive(Default)]
pub struct Shapes { v: Vec<Shape>, m: Map<Shape, Sh> }
impl Shapes {
    pub fn get(&mut self, s: Sh) -> Shape {
        if s as usize >= self.v.len() { let n = self.v.len(); self.v.extend_from_slice(&SHAPES.read().unwrap().0[n..]) }
        self.v[s as usize]
    }
    pub fn mk(&mut self, s: Shape) -> Sh {
        if let Some(&i) = self.m.get(&s) { return i }
        if let Some(&i) = SHAPES.read().unwrap().1.get(&s) { self.m.insert(s, i); return i }
        let mut g = SHAPES.write().unwrap();
        let n = g.0.len() as Sh;
        let i = *g.1.entry(s).or_insert(n);
        if i == n { g.0.push(s) }
        self.m.insert(s, i);
        i
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PK {
    Data,
    /// A type or a family with so many arguments, unbundled. el: the argument is a proposition (a uniform use).
    Type { arity: u32, el: bool },
    Proof(Sh),
}
#[derive(Clone, Debug)]
pub struct Param { /// Lean's text has an arrow here
    pub anon: bool, pub name: String, pub mode: Mode, pub kind: PK, /// the name of its code, for a Type
    pub code: String, pub code_mode: Mode,
    /// In a hand-written code instance: the mode and name, and those of its code.
    pub coded: Option<(Mode, String, Option<(Mode, String)>)>,
    /// A proposition as a type (level::plain); its code is a Mere.
    pub plain: bool }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Res { Data, Former, Pred, Proof(Sh) }
#[derive(Clone, Debug)]
pub struct Sig {
    pub params: Vec<Param>,
    pub res: Res,
    /// For each parameter: whether Main (or Code and Form) takes its code, and whether Coded does.
    pub takes: Vec<bool>,
    pub coded_takes: Vec<bool>,
    /// A type that shows its instances: its code does not look them up.
    pub rigid: bool,
    /// A predicate has a record.
    pub form: bool,
    /// At a use in a proof: the type parameters that get a proposition's form in this shape, where they would get El of it.
    pub forms: Vec<(usize, Sh)>,
    /// The body couldn't be translated, so all codes are taken.
    pub broken: bool,
}
impl Sig {
    /// With codes for the propositions.
    pub fn at_codes(&self) -> Sig { let mut s = self.clone(); for (i, p) in s.params.iter_mut().enumerate() { if p.plain { (p.kind, p.plain, s.takes[i]) = (PK::Data, false, false) } } s }
    /// The mode of a parameter, in the code instance or not.
    pub fn mode(&self, p: &Param, coded: bool) -> Mode { if coded && (p.mode == Mode::Explicit || self.rigid) { Mode::Implicit } else { p.mode } }
    /// A use has at least so many arguments.
    pub fn least(&self) -> usize {
        if self.res == Res::Former { return self.params.len() }
        self.params.iter().rposition(|p| p.mode != Mode::Explicit || match p.kind { PK::Data => false, PK::Proof(s) => s != EL, _ => true }).map_or(0, |k| k + 1)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Style { Native, Stored }

type Cell = OnceLock<Result<Arc<Sig>, Fail>>;
static SIGS: LazyLock<Vec<Cell>> = LazyLock::new(|| env().names.iter().map(|_| Cell::new()).collect());
static OF_COPIES: LazyLock<Mutex<Map<ItemId, &'static Cell>>> = LazyLock::new(Default::default);
fn cell(i: ItemId) -> &'static Cell { SIGS.get(i as usize).unwrap_or_else(|| OF_COPIES.lock().unwrap().entry(i).or_insert_with(|| Box::leak(Default::default()))) }

/// A predicate that is no class: its form abbreviates El of its code.
pub fn light(c: Name) -> bool {
    (sealed(c) && !env().late.contains(&c) || crate::ind::as_data(c) || matches!(decl(c).kind, Kind::Def(..)) && !class_alias(c)) && !decl(c).class && !env().heads.contains(&c) && crate::base::all(c).is_empty() && env().former(decl(c).ty) == Some(false)
}
pub fn is_aux_proof(c: Name) -> bool {
    let s = show(c).rsplit('.').next().unwrap();
    s.starts_with("_proof_") || s.starts_with("proof_") && !s.starts_with("proof_irrel")
}
/// Its codes are computed from its proof, and not all taken.
pub fn lean_proof(c: Name) -> bool { is_aux_proof(c) || decl(c).instance }
/// The theorems of base/CODES.txt take only the codes that their proofs name, and so does what Lean made for them.
pub fn spare(c: Name) -> bool {
    static LIST: LazyLock<Set<&str>> = LazyLock::new(|| include_str!("../base/CODES.txt").lines().collect());
    let s = show(c);
    let s = s.strip_prefix("_private.").and_then(|p| p.split_once(".0.")).map_or(s, |p| p.1);
    LIST.contains(s) || decl(c).range.is_none() && s.rsplit_once('.').is_some_and(|p| LIST.contains(p.0))
}
pub fn own_codes(c: Name) -> bool { lean_proof(c) || spare(c) }

impl Tr {
    pub fn sh(&mut self, s: Shape) -> Sh { self.shapes.mk(s) }
    pub fn shape(&mut self, s: Sh) -> Shape { self.shapes.get(s) }

    /// The written proposition, with ≠ ≥ > read as what they abbreviate.
    pub fn view(&mut self, p: E) -> E {
        let Some(c) = self.cx.head_const(p) else { return p };
        let k = &self.known;
        if c == k.ne || c == k.ge || c == k.gt {
            let (f, xs) = self.cx.spine(p);
            let Const(_, ls) = self.cx.n(f) else { unreachable!() };
            if xs.len() == if c == k.ne { 3 } else { 4 } {
                let v = self.cx.const_value(c, ls).unwrap();
                return self.cx.beta(v, &xs);
            }
        }
        p
    }
    pub fn has_form(&mut self, p: E) -> bool {
        let (f, xs) = self.cx.spine(p);
        let Const(c, ls) = self.cx.n(f) else { return false };
        let (_, s) = self.use_sig(c, ls);
        s.res == Res::Pred && s.form && s.params.len() == xs.len()
    }
    /// A parameter of the item that is a proposition, as a type.
    pub fn is_plain(&self, x: E) -> bool { matches!(self.cx.n(x), Local(_, t, UNBUNDLED) if self.family(t).is_some_and(|f| self.cx.is_zero(f.1))) }
    /// Its Sort.
    pub fn plain_sort(&mut self, x: E) -> L {
        let k = self.cx.level(x) as usize - 1;
        let n = level::plain(level::item_mask(self.l.item).0).iter().find(|p| p.0 == k).unwrap().1;
        let l = self.cx.lmk(LN::Param(n));
        self.cx.lsucc(l)
    }
    /// The shape of p inside the item whose signature has s for it.
    pub fn own_shape(&mut self, s: Sh, p: E) -> Sh { if level::plain(level::item_mask(self.l.item).0).is_empty() { s } else { self.shape_of(p, Style::Native, false) } }
    /// The shape of a written proposition.
    pub fn shape_of(&mut self, p: E, style: Style, inst: bool) -> Sh {
        let p = if style == Style::Native { self.view(p) } else { p };
        if let Pi(a, b) = self.cx.n(p) {
            if style == Style::Stored && !inst { return EL }
            let d = if self.cx.is_prop(a) { Some(if style == Style::Native { self.shape_of(a, style, false) } else { EL }) } else { None };
            let l = self.cx.above(&[p]);
            let x = self.cx.local(l, a, 0);
            let b = self.cx.inst(b, &[x]);
            let c = self.shape_of(b, style, inst);
            if style == Style::Stored && c == EL { return EL }
            return self.sh(Shape::Pi(d, c));
        }
        let (f, xs) = self.cx.spine(p);
        if style == Style::Native && self.is_plain(f) { return self.sh(Shape::Var) }
        let Const(c, _) = self.cx.n(f) else { return EL };
        let k = self.known.clone();
        if [k.eq, k.and, k.iff, k.or, k.not, k.exists, k.tru, k.fals].contains(&c) {
            if style == Style::Stored { return EL }
            let n = xs.len();
            let s = if c == k.eq && n == 3 { Shape::Path }
                else if c == k.tru { Shape::True } else if c == k.fals { Shape::False }
                else if c == k.not && n == 1 { Shape::Not(self.shape_of(xs[0], style, false)) }
                else if c == k.exists && n == 2 {
                    if let Lam(a, b) = self.cx.n(xs[1]) {
                        let l = self.cx.above(&[p]);
                        let x = self.cx.local(l, a, 0);
                        let b = self.cx.inst(b, &[x]);
                        Shape::Ex(self.shape_of(b, style, false))
                    } else if self.is_plain(self.cx.head(xs[1])) { Shape::Ex(self.sh(Shape::Var)) } else { Shape::Ex(EL) }
                } else if n == 2 {
                    let (a, b) = (self.shape_of(xs[0], style, false), self.shape_of(xs[1], style, false));
                    if c == k.and { Shape::And(a, b) } else if c == k.iff { Shape::Iff(a, b) } else { Shape::Or(a, b) }
                } else { Shape::El };
            return self.sh(s);
        }
        if self.has_form(p) { self.sh(Shape::Rec) } else { EL }
    }
    /// A plain type whose elements are equal by η: premises as they are written, and a box around =, ∨ and ∃.
    pub fn strict_shape(&mut self, p: E) -> Sh {
        let p = self.view(p);
        if let Pi(a, b) = self.cx.n(p) {
            let d = self.cx.is_prop(a).then(|| self.shape_of(a, Style::Native, false));
            let l = self.cx.above(&[p]);
            let x = self.cx.local(l, a, 0);
            let b = self.cx.inst(b, &[x]);
            let c = self.strict_shape(b);
            return self.sh(Shape::Pi(d, c));
        }
        let (f, xs) = self.cx.spine(p);
        let (Const(c, _), k) = (self.cx.n(f), self.known.clone()) else { return EL };
        if (c == k.and || c == k.iff) && xs.len() == 2 {
            let (a, b) = (self.strict_shape(xs[0]), self.strict_shape(xs[1]));
            return self.sh(if c == k.and { Shape::And(a, b) } else { Shape::Iff(a, b) });
        }
        if c == k.eq || c == k.or || c == k.exists { EL } else { self.shape_of(p, Style::Native, false) }
    }
    /// The shape of a stored proof of p, in a type of the Sort l if it is a field.
    pub fn stored_shape(&mut self, p: E, within: Option<L>, plain: bool) -> Sh {
        let atom = self.shape_of(p, Style::Stored, false);
        let s = if plain { self.strict_shape(p) } else { atom };
        let Some(l) = within.filter(|&l| !self.cx.is_zero(l)) else { return s };
        for s in [s, atom] {
            let Some(k) = self.form_sort(s, p) else { return s };
            let j = self.cx.lmk(LN::Max(k, l));
            if self.cx.level_eq(j, l) { return s }
        }
        EL
    }
    /// g is data for the generic item, and t, the same text at the use's levels, is a proposition.
    fn shape_both(&mut self, g: E, t: E) -> Sh {
        let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(g), self.cx.n(t)) else { return EL };
        let d = if self.cx.is_prop(a) { Some(EL) } else if self.cx.is_prop(a2) { Some(self.shape_both(a, a2)) } else { None };
        let (l, l2) = (self.cx.above(&[g]), self.cx.above(&[t]));
        let (x, x2) = (self.cx.local(l, a, 0), self.cx.local(l2, a2, 0));
        let (b, b2) = (self.cx.inst(b, &[x]), self.cx.inst(b2, &[x2]));
        let c = self.shape_both(b, b2);
        self.sh(Shape::Pi(d, c))
    }
    /// The generic shape s of the proposition g, at the use's levels, where t is its text.
    fn shape_again(&mut self, s: Sh, g: E, t: E) -> Sh {
        let (g, t) = if matches!(self.shape(s), Shape::El | Shape::Rec) { return s } else { (self.view(g), self.view(t)) };
        let parts = |c: &mut Tr, e| c.cx.spine(e).1;
        let r = match self.shape(s) {
            Shape::Pi(d, c) => {
                let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(g), self.cx.n(t)) else { unreachable!() };
                let d = match d { Some(d) => Some(self.shape_again(d, a, a2)), None => if self.cx.is_prop(a2) { Some(self.shape_both(a, a2)) } else { None } };
                let (l, l2) = (self.cx.above(&[g]), self.cx.above(&[t]));
                let (x, x2) = (self.cx.local(l, a, 0), self.cx.local(l2, a2, 0));
                let (b, b2) = (self.cx.inst(b, &[x]), self.cx.inst(b2, &[x2]));
                Shape::Pi(d, self.shape_again(c, b, b2))
            }
            Shape::And(a, b) | Shape::Iff(a, b) | Shape::Or(a, b) => {
                let (x, y) = (parts(self, g), parts(self, t));
                let (a, b) = (self.shape_again(a, x[0], y[0]), self.shape_again(b, x[1], y[1]));
                match self.shape(s) { Shape::And(..) => Shape::And(a, b), Shape::Iff(..) => Shape::Iff(a, b), _ => Shape::Or(a, b) }
            }
            Shape::Not(a) => { let (x, y) = (parts(self, g), parts(self, t)); Shape::Not(self.shape_again(a, x[0], y[0])) }
            Shape::Ex(b) if b != EL => {
                let (x, y) = (parts(self, g), parts(self, t));
                let (Lam(a, p), Lam(a2, q)) = (self.cx.n(x[1]), self.cx.n(y[1])) else { unreachable!() };
                let (l, l2) = (self.cx.above(&[g]), self.cx.above(&[t]));
                let (u, v) = (self.cx.local(l, a, 0), self.cx.local(l2, a2, 0));
                let (p, q) = (self.cx.inst(p, &[u]), self.cx.inst(q, &[v]));
                Shape::Ex(self.shape_again(b, p, q))
            }
            o => o,
        };
        self.sh(r)
    }
    /// The written type ends in a Sort after so many Π.
    pub fn family(&self, mut t: E) -> Option<(u32, L)> {
        let mut n = 0;
        while let Pi(_, b) = self.cx.n(t) { t = b; n += 1 }
        if let Sort(l) = self.cx.n(t) { Some((n, l)) } else { None }
    }

    pub fn use_sig(&mut self, c: Name, ls: Ls) -> (Use, Arc<Sig>) {
        if let Some(r) = self.uses.get(&(c, ls)) { return r.clone() }
        let u = level::resolve(&mut self.cx, c, ls);
        let s = if u.uniform { self.sig_at(&u, c, ls) } else { self.sig(u.item) };
        self.uses.insert((c, ls), (u.clone(), s.clone()));
        (u, s)
    }
    pub fn sig(&mut self, item: ItemId) -> Arc<Sig> {
        let r = cell(item).get_or_init(|| self.aside(|t| { t.l.item = item; t.make_sig(item) }).map(Arc::new)).clone();
        r.unwrap_or_else(|f| crate::fail!("blocked", "{}: {} {}", show(level::item_const(item).0), f.kind, f.msg))
    }
    /// The generic item's signature, as a use at zeros sees it.
    fn sig_at(&mut self, u: &Use, c: Name, ls: Ls) -> Arc<Sig> {
        let mut s = (*self.sig(u.item)).clone();
        let own = level::own_levels(&mut self.cx, u.item);
        let own = self.cx.levels(&own);
        let (g, t) = (self.cx.const_type(c, own), self.cx.const_type(c, ls));
        let n = s.params.len();
        let ((xs, r), (ys, r2)) = (self.cx.open_pis(g, 1, n), self.cx.open_pis(t, 1, n));
        for i in 0..n {
            let (a, b) = (self.cx.local_type(xs[i]), self.cx.local_type(ys[i]));
            s.params[i].kind = match s.params[i].kind {
                PK::Type { arity, .. } => PK::Type { arity, el: self.cx.is_zero(self.family(b).unwrap().1) },
                PK::Data => if self.cx.is_prop(b) { PK::Proof(self.shape_both(a, b)) } else { PK::Data },
                PK::Proof(h) => PK::Proof(self.shape_again(h, a, b)),
            }
        }
        s.res = match s.res {
            Res::Data if self.cx.is_prop(r2) => Res::Proof(self.shape_both(r, r2)),
            Res::Proof(h) => Res::Proof(self.shape_again(h, r, r2)),
            o => o,
        };
        Arc::new(s)
    }
    /// The local m stands in g only at the head of what a Π binds or gives.
    fn only_leaves(&mut self, g: E, m: E) -> bool {
        if let Pi(a, b) = self.cx.n(g) {
            let l = self.cx.above(&[g]);
            let x = self.cx.local(l, a, 0);
            let b = self.cx.inst(b, &[x]);
            return self.only_leaves(a, m) && self.only_leaves(b, m);
        }
        let (f, mut xs) = self.cx.spine(g);
        if f != m { xs.push(f) }
        xs.iter().all(|&x| self.cx.abstr(x, &[m]) == x)
    }
    fn with_forms(&mut self, s: Sh, g: E, ms: &[(E, Sh)]) -> Sh {
        if let (Shape::Pi(d, c), Pi(a, b)) = (self.shape(s), self.cx.n(g)) {
            let l = self.cx.above(&[g]);
            let x = self.cx.local(l, a, 0);
            let b = self.cx.inst(b, &[x]);
            let r = Shape::Pi(d.map(|d| self.with_forms(d, a, ms)), self.with_forms(c, b, ms));
            return self.sh(r);
        }
        let g = if matches!(self.shape(s), Shape::El | Shape::Rec) { g } else { self.view(g) };
        let (f, xs) = self.cx.spine(g);
        let r = match self.shape(s) {
            Shape::And(a, b) => Shape::And(self.with_forms(a, xs[0], ms), self.with_forms(b, xs[1], ms)),
            Shape::Iff(a, b) => Shape::Iff(self.with_forms(a, xs[0], ms), self.with_forms(b, xs[1], ms)),
            Shape::Or(a, b) => Shape::Or(self.with_forms(a, xs[0], ms), self.with_forms(b, xs[1], ms)),
            Shape::Not(a) => Shape::Not(self.with_forms(a, xs[0], ms)),
            Shape::Ex(b) => { let l = self.cx.above(&[g]); let x = self.cx.local(l, xs[0], 0); let q = self.cx.beta(xs[1], &[x]); Shape::Ex(self.with_forms(b, q, ms)) }
            _ => return ms.iter().find(|m| s == EL && m.0 == f).map_or(s, |m| m.1),
        };
        self.sh(r)
    }
    /// The type parameters of c that may get a form at the levels ls, each with the place of its level among the item's.
    fn may_get_forms(&mut self, u: &Use, s: &Sig, c: Name, ls: Ls) -> Vec<(usize, usize)> {
        let own = level::own_levels(&mut self.cx, u.item);
        let zeros = level::item_const(u.item).1;
        let (g, at) = (self.cx.levels(&own), self.cx.ls(ls));
        let g = self.cx.const_type(c, g);
        let (xs, r) = self.cx.open_pis(g, 1, s.params.len());
        let written: Vec<usize> = level::order(c).into_iter().filter(|&k| !zeros[k]).collect();
        let mut found: Vec<(usize, usize)> = level::plain(c).iter().enumerate().filter(|p| p.1.0 < s.params.len() && s.params[p.1.0].plain).map(|(j, p)| (p.0, written.len() + j)).collect();
        for (i, p) in s.params.iter().enumerate() {
            if !matches!(p.kind, PK::Type { .. }) || s.takes[i] || p.plain || !u.uniform { continue }
            let Some(k) = self.family(self.cx.local_type(xs[i])).and_then(|f| own.iter().position(|&l| l == f.1)) else { continue };
            if !self.cx.is_zero(at[k]) { continue }
            // The level stands nowhere else: with another level there, only this binder changes.
            let mut other = own.clone();
            other[k] = self.cx.lsucc(own[k]);
            let other = self.cx.levels(&other);
            let (mut t, mut t2, mut alone) = (g, self.cx.const_type(c, other), true);
            for j in 0..xs.len() { let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(t), self.cx.n(t2)) else { unreachable!() }; alone &= j == i || a == a2; (t, t2) = (b, b2) }
            if !alone || t != t2 { continue }
            let rest: Vec<E> = xs[i + 1..].iter().map(|&x| self.cx.local_type(x)).chain([r]).collect();
            // Only proofs change their shape, so no other parameter may name it.
            if (i + 1..xs.len()).any(|j| !matches!(s.params[j].kind, PK::Proof(_)) && self.cx.abstr(rest[j - i - 1], &xs[i..=i]) != rest[j - i - 1]) { continue }
            if rest.iter().all(|&a| self.only_leaves(a, xs[i])) { found.push((i, written.iter().position(|&j| j == k).unwrap())) }
        }
        found
    }
    /// As use_sig, for a proof with the arguments xs: a proposition that stands for a type keeps its shape where the item allows it.
    pub fn use_sig_at(&mut self, c: Name, ls: Ls, xs: &[E]) -> (Use, Arc<Sig>) {
        let (mut u, s) = self.use_sig(c, ls);
        if !self.cheap() || !u.uniform && level::plain(c).is_empty() { return (u, s) }
        let may = match self.may_form.get(&(c, ls)) { Some(m) => m.clone(), None => { let m = self.may_get_forms(&u, &s, c, ls); self.may_form.insert((c, ls), m.clone()); m } };
        let (mut forms, mut levels, t) = (vec![], u.alevels.split(", ").map(String::from).collect::<Vec<_>>(), self.cx.const_type(c, ls));
        for (i, k) in may {
            let (PK::Type { arity, .. }, true) = (s.params[i].kind, i < xs.len()) else { continue };
            let mut d = t;
            for _ in 0..i { let Pi(_, b) = self.cx.n(d) else { unreachable!() }; d = b }
            let Pi(d, _) = self.cx.n(d) else { unreachable!() };
            let d = self.cx.inst(d, &xs[..i]);
            let l = self.cx.above(&[d, xs[i]]);
            let ys = self.cx.open_pis(d, l, arity as usize).0;
            let b = self.cx.beta(xs[i], &ys);
            let h = self.shape_of(b, Style::Native, false);
            let mut lams = (xs[i], 0);
            while let Lam(_, b) = self.cx.n(lams.0) { lams = (b, lams.1 + 1) }
            if h != EL && lams.1 >= arity && (!s.takes[i] || crate::cases::lemmas()) { forms.push((i, h)); levels[k] = self.form_lev(h, b) }
        }
        if forms.is_empty() { return (u, s) }
        u.alevels = levels.join(", ");
        let key = (c, ls, forms.clone());
        if let Some(s) = self.formed.get(&key) { return (u, s.clone()) }
        let own = level::own_levels(&mut self.cx, u.item);
        let g = self.cx.levels(&own);
        let g = self.cx.const_type(c, g);
        let (ys, r) = self.cx.open_pis(g, 1, s.params.len());
        let (mut s, ms) = ((*s).clone(), forms.iter().map(|f| (ys[f.0], f.1)).collect::<Vec<_>>());
        for (i, &y) in ys.iter().enumerate() { if let PK::Proof(h) = s.params[i].kind { let a = self.cx.local_type(y); s.params[i].kind = PK::Proof(self.with_forms(h, a, &ms)) } }
        if let Res::Proof(h) = s.res { s.res = Res::Proof(self.with_forms(h, r, &ms)) }
        s.forms = forms;
        let s = Arc::new(s);
        self.formed.insert(key, s.clone());
        (u, s)
    }
    /// A closed number above some thousands stands in t. antt runs a sum with it in unary where it looks for what determines an implicit argument.
    fn large_number(&mut self, t: E) -> bool {
        let (mut todo, mut seen) = (vec![t], Set::default());
        while let Some(e) = todo.pop() {
            if !seen.insert(e) { continue }
            if self.cx.loose(e) == 0 && matches!(self.cx.n(e), App(..) | Nat(_) | Const(..)) {
                let (f, xs) = self.cx.spine(e);
                let number = match self.cx.n(f) {
                    Nat(_) => true,
                    Const(c, _) if xs.is_empty() => matches!(decl(c).kind, Kind::Def(..)) && { let u = self.cx.infer(e); self.cx.head_const(u) == Some(self.known.nat) },
                    Const(c, _) => xs.len() == 6 && ["HPow.hPow", "HMul.hMul", "HAdd.hAdd"].contains(&show(c)) && self.cx.head_const(xs[2]) == Some(self.known.nat),
                    _ => false,
                };
                if number {
                    let w = self.cx.quiet(|c| c.whnf(e));
                    if let Nat(n) = self.cx.n(w) { if self.cx.nats[n as usize].small().is_none_or(|n| n > 3000) { return true } }
                }
            }
            self.cx.n(e).map(|x, _| { todo.push(x); x });
        }
        false
    }
    /// The telescope as written, with all codes taken.
    pub fn plain_sig(&mut self, item: ItemId) -> Sig { self.sig_of(item, usize::MAX, true) }
    fn sig_of(&mut self, item: ItemId, most: usize, native: bool) -> Sig {
        let c = level::item_const(item).0;
        let d = decl(c);
        let own = level::own_levels(&mut self.cx, item);
        let own = self.cx.levels(&own);
        let t = self.cx.const_type(c, own);
        let proof = self.cx.is_prop(t);
        let bs = env().binders(d.ty);
        let mut n = bs.len().min(most);
        let aux = proof && is_aux_proof(c);
        if aux { n = n.min(level::aux_arity(&mut self.cx, c)) }
        // what Lean took out of a client's theorem is stated as a theorem is
        let in_theorem = aux && crate::cases::on() && !crate::table::has(item) && show(c).rsplit_once('.').and_then(|p| find(p.0).or_else(|| p.0.strip_prefix("_private.").and_then(|p| p.split_once(".0.")).and_then(|p| find(p.1)))).is_some_and(|p| matches!(decl(p).kind, Kind::Thm(_)));
        let style = if proof && (!aux || in_theorem) && native { Style::Native } else { Style::Stored };
        let fields_from = if let (Kind::Ctor { params, .. }, false) = (&d.kind, proof && (most != usize::MAX || !matches!(&d.kind, Kind::Ctor { ind, .. } if matches!(&decl(*ind).kind, Kind::Ind(i) if i.structure_like())))) { *params } else { usize::MAX };
        let explicit = bs.iter().any(|b| matches!(b.1, Bi::Implicit | Bi::Strict)) && self.apart(|s| s.large_number(t)).unwrap_or(true);
        let like = matches!(&d.kind, Kind::Ctor { ind, .. } if matches!(&decl(*ind).kind, Kind::Ind(i) if i.structure_like()));
        let (xs, r) = self.cx.open_pis(t, 1, n);
        let mut params: Vec<Param> = vec![];
        let mut taken: Set<String> = level::level_params(item).into_iter().collect();
        let mut k = 0;
        let local = if most == usize::MAX { self.local_instances(c, &bs, &xs, r) } else { vec![false; xs.len()] };
        for (i, &x) in xs.iter().enumerate() {
            let a = self.cx.local_type(x);
            let (raw, bi) = (show(bs[i].0), if local[i] { Bi::Inst } else { bs[i].1 });
            let mode = match bi { Bi::Explicit => Mode::Explicit, Bi::Inst => Mode::Inst, _ if explicit => Mode::Explicit, _ => Mode::Implicit };
            let kind = match self.family(a) {
                Some((arity, l)) if !self.cx.is_zero(l) && i < fields_from => PK::Type { arity, el: false },
                Some(_) => PK::Data,
                None => if !self.cx.is_prop(a) { PK::Data }
                    else if i >= fields_from { let l = self.cx.sort_of(r); PK::Proof(self.stored_shape(a, Some(l), like)) }
                    else if i < fields_from && style == Style::Stored && bi != Bi::Inst && most == usize::MAX { PK::Proof(self.stored_shape(a, None, true)) }
                    else if let Some(plain) = (bi != Bi::Inst && most == usize::MAX && level::plain(c).is_empty()).then(|| self.in_data(x, &xs[i + 1..], r)).flatten() { PK::Proof(self.stored_shape(a, None, plain)) }
                    else { PK::Proof(self.shape_of(a, if i >= fields_from { Style::Stored } else { style }, bi == Bi::Inst && i < fields_from)) },
            };
            let plain = raw.is_empty() || raw.starts_with('_') || raw.starts_with("inst") || raw == "[anonymous]";
            let mut name = if !plain { names().param(raw) } else if mode == Mode::Inst { k += 1; names().param(&format!("i{k}")) } else { names().param(if matches!(kind, PK::Proof(_)) { "h" } else { "a" }) };
            while !taken.insert(name.clone()) { name = names().param(&format!("{name}'")) }
            params.push(Param { name, mode, kind, code: String::new(), code_mode: Mode::Inst, coded: None, anon: false, plain: false });
        }
        for p in &mut params {
            if let PK::Type { .. } = p.kind {
                let mut name = names().param(&format!("c{}", p.name));
                while !taken.insert(name.clone()) { name = names().param(&format!("{name}'")) }
                p.code = name;
            }
        }
        use crate::names::Bound;
        let kinds: Vec<Bound> = params.iter().map(|p| match p.kind { PK::Data => Bound::Data, PK::Type { .. } => Bound::Type, PK::Proof(_) => Bound::Proof }).collect();
        let labels = match d.kind { Kind::Ctor { ind, params, .. } if matches!(&decl(ind).kind, Kind::Ind(i) if i.fields.is_some()) && crate::base::all(ind).is_empty() => Some((params, crate::names::plain_fields(ind))), _ => None };
        for (p, x) in params.iter_mut().zip(crate::names::telescope(&self.cx, &xs, r, &bs, &kinds, labels)) { (p.name, p.code, p.anon) = x }
        for &(i, _) in level::plain(c) {
            let mut name = names().param(&format!("m{}{}", if params[i].name.chars().count() > 2 { "_" } else { "" }, params[i].name));
            while params.iter().any(|p| p.name == name || p.code == name) { name.push('\'') }
            let p = &mut params[i];
            (p.kind, p.code, p.plain) = (PK::Type { arity: self.family(self.cx.local_type(xs[i])).unwrap().0, el: true }, name, true);
        }
        if !proof && most == usize::MAX && !d.instance && !d.matcher && !d.aux_rec && !d.no_confusion && matches!(d.kind, Kind::Ind(_) | Kind::Def(..) | Kind::Opaque(_)) && d.range.is_some()
            && crate::note::row(c).is_none() && !env().casts.contains(&c) { self.categories(&xs, &mut params); self.untold_binders(&xs, r, &mut params) }
        let res = if proof && aux && !in_theorem { Res::Proof(self.stored_shape(r, None, true)) } else if proof { Res::Proof(self.shape_of(r, style, false)) }
            else if let Sort(l) = self.cx.n(r) { if self.cx.is_zero(l) { Res::Pred } else { Res::Former } } else { Res::Data };
        let all: Vec<bool> = params.iter().map(|p| matches!(p.kind, PK::Type { .. })).collect();
        let rigid = res == Res::Former && sealed(c);
        Sig { params, res, takes: all.clone(), coded_takes: all, form: res == Res::Pred, forms: vec![], broken: false, rigid }
    }
    /// The hypothesis x is an argument of data in a later binder or in r: whether data takes it in its plain form.
    fn in_data(&mut self, x: E, later: &[E], r: E) -> Option<bool> {
        let mut todo: Vec<E> = later.iter().map(|&y| self.cx.local_type(y)).chain([r]).collect();
        let (mut seen, mut found) = (Set::default(), None);
        while let Some(e) = todo.pop() {
            if self.cx.level(e) < self.cx.level(x) || !seen.insert(e) { continue }
            let (f, ys) = self.cx.spine(e);
            if let (Const(k, ls), Some(j)) = (self.cx.n(f), ys.iter().position(|&y| y == x)) {
                if !matches!(decl(k).kind, Kind::Thm(_)) && !matches!(show(k), "Eq" | "HEq") {
                    if let Ok(s) = attempt(|| self.use_sig(k, ls).1) { if let (false, Some(PK::Proof(t))) = (matches!(s.res, Res::Proof(_)), s.params.get(j).map(|p| p.kind)) { found = Some(found.unwrap_or(true) && t != EL) } }
                }
            }
            if ys.is_empty() { self.cx.n(e).map(|y, _| { todo.push(y); y }); } else { todo.push(f); todo.extend(ys) }
        }
        found
    }
    /// An implicit binder that only instances name is explicit.
    fn untold_binders(&mut self, xs: &[E], r: E, params: &mut [Param]) {
        let mut tell: Vec<E> = (0..xs.len()).filter(|&i| params[i].mode == Mode::Explicit).map(|i| self.cx.local_type(xs[i])).chain([r]).collect();
        for i in (0..xs.len()).rev() {
            if params[i].mode != Mode::Implicit { continue }
            if !tell.iter().any(|&t| crate::dec_elim::mentions(self, t, &xs[i..=i])) { params[i].mode = Mode::Explicit }
            tell.push(self.cx.local_type(xs[i]));
        }
    }
    fn categories(&mut self, xs: &[E], params: &mut [Param]) {
        let (types, mut modes): (Vec<bool>, Vec<Mode>) = params.iter().map(|p| (matches!(p.kind, PK::Type { .. }), p.mode)).unzip();
        categories(&self.cx, xs, &types, &mut modes);
        for (p, m) in params.iter_mut().zip(modes) { p.mode = m }
    }
    fn make_sig(&mut self, item: ItemId) -> Sig {
        let s = self.make_sig_at(item);
        if crate::base::row(item, "main").is_none() { self.firsts(item, &s) }
        s
    }
    /// Types, and instances over types alone, stand first in a run of brackets.
    fn firsts(&mut self, item: ItemId, s: &Sig) {
        let (c, own) = (level::item_const(item).0, level::own_levels(&mut self.cx, item));
        let own = self.cx.levels(&own);
        let t = self.cx.const_type(c, own);
        let xs = self.cx.open_pis(t, 1, s.params.len()).0;
        let (mut late, mut first, mut moves, mut behind): (Vec<E>, Set<String>, bool, bool) = Default::default();
        for (p, &x) in s.params.iter().zip(&xs) {
            let t = self.cx.local_type(x);
            if (matches!(p.kind, PK::Type { .. }) || p.mode != Mode::Explicit && self.is_class(t)) && !crate::dec_elim::mentions(self, t, &late) {
                first.insert(p.name.clone());
                if !p.code.is_empty() { first.insert(p.code.clone()); }
                moves |= behind && p.mode != Mode::Explicit;
            } else { late.push(x); behind = true }
            if p.mode == Mode::Explicit { behind = false }
        }
        if moves { FIRST.write().unwrap().insert(item, Arc::new(first)); }
    }
    fn make_sig_at(&mut self, item: ItemId) -> Sig {
        if let Some(s) = crate::table::sig(self, item) { return s }
        let c = level::item_const(item).0;
        let mut s = self.plain_sig(item);
        if let Some(row) = crate::base::row(item, "main") {
            if row.binders.len() > s.params.len() { crate::fail!("base", "{} has {} binders", show(c), s.params.len()) }
            s = self.sig_of(item, row.binders.len(), row.native);
            let coded = crate::base::row(item, "coded");
            for (i, b) in row.binders.iter().enumerate() {
                let p = &mut s.params[i];
                (p.mode, p.name) = (b.0, b.1.clone());
                s.takes[i] = b.2.is_some();
                let cb = coded.and_then(|r| r.binders.get(i)).and_then(|b| b.2.as_ref());
                s.coded_takes[i] = cb.is_some();
                if let Some(x) = b.2.as_ref() { (p.code_mode, p.code) = x.clone() }
                p.coded = coded.and_then(|r| r.binders.get(i)).cloned();
                if let (PK::Proof(_), false) = (p.kind, row.native) { p.kind = PK::Proof(EL) }
            }
            if let (Res::Proof(_), false) = (s.res, row.native) { s.res = Res::Proof(EL) }
            s.form = crate::base::row(item, "form").is_some() && show(c).starts_with("TrBase.");
            return s;
        }
        match decl(c).kind {
            Kind::Ind(_) | Kind::Ctor { .. } | Kind::Rec(_) => crate::ind::takes(self, item, &mut s),
            Kind::Thm(_) | Kind::Def(..) | Kind::Opaque(_) => {
                if crate::dec::sure_exact(c) && !crate::base::twin(item).is_some_and(|t| t.labels.iter().any(|l| l.contains("hlevel"))) { if let Ok((a, _)) = attempt(|| self.body_takes(item, &s)) { for (i, p) in s.params.iter().enumerate() { if p.plain { s.takes[i] = a[i] } } } }
                if matches!(s.res, Res::Proof(_)) && !own_codes(c) { return s }
                match attempt(|| self.body_takes(item, &s)) {
                    Ok((a, b)) => (s.takes, s.coded_takes) = (a, b),
                    Err(_) => s.broken = true,
                }
                if light(c) { s.form = false }
                self.not_sought(item, &mut s);
            }
            _ => {}
        }
        self.told_later(item, &mut s);
        s
    }
}

/// A category whose level of morphisms no explicit argument tells is explicit, and its type of objects implicit.
fn categories(cx: &Cx, xs: &[E], types: &[bool], modes: &mut [Mode]) {
    fn add(cx: &Cx, ls: &[L], r: &mut Set<Name>) { for &(mut l) in ls { while let LN::Succ(k) = cx.ln(l) { l = k } if let LN::Param(u) = cx.ln(l) { r.insert(u); } } }
    let (mut shown, mut seen): (Set<Name>, Set<E>) = Default::default();
    for (i, &x) in xs.iter().enumerate() {
        let mut todo = vec![cx.local_type(x)];
        if types[i] { while let Pi(_, b) = cx.n(todo[0]) { todo[0] = b } } else if modes[i] != Mode::Explicit { continue }
        while let Some(e) = todo.pop() {
            if !seen.insert(e) { continue }
            if cx.is(e, "CategoryTheory.ObjectProperty") { continue }
            match cx.n(e) { Const(k, l) => if show(k) != "CategoryTheory.ObjectProperty" { add(cx, &cx.ls(l), &mut shown) }, Sort(l) => add(cx, &[l], &mut shown), n => { n.map(|y, _| { todo.push(y); y }); } }
        }
    }
    for i in (0..xs.len()).rev() {
        let (f, ys) = cx.spine(cx.local_type(xs[i]));
        let Const(k, ls) = cx.n(f) else { continue };
        if modes[i] != Mode::Inst || !matches!(show(k), "CategoryTheory.Category" | "CategoryTheory.CategoryStruct" | "Quiver" | "CategoryTheory.ReflQuiver" | "CategoryTheory.Bicategory" | "CategoryTheory.Groupoid") { continue }
        let mut own = Set::default();
        add(cx, &cx.ls(ls), &mut own);
        if own.is_subset(&shown) { continue }
        shown.extend(own);
        modes[i] = Mode::Explicit;
        if let Some(j) = xs.iter().position(|&x| x == ys[0]) { modes[j] = Mode::Implicit }
    }
}

static FIRST: LazyLock<RwLock<Map<ItemId, Arc<Set<String>>>>> = LazyLock::new(Default::default);
/// The names of the parts of copies.
static COPIED: LazyLock<RwLock<Map<String, ItemId>>> = LazyLock::new(Default::default);
pub fn copied(name: &str, item: ItemId) { if !COPIED.read().unwrap().contains_key(name) { COPIED.write().unwrap().insert(name.into(), item); } }
/// The order in which the binders of this name, or the arguments of a call, are written. None stands for an explicit one.
pub fn order<'a>(name: &str, labels: impl Iterator<Item = Option<&'a str>>) -> Option<Vec<usize>> {
    let item = COPIED.read().unwrap().get(name).copied().or_else(|| names().constant(name))?;
    let first = FIRST.read().unwrap().get(&item)?.clone();
    let mut run = 0;
    let mut keys: Vec<(u32, bool, usize)> = labels.enumerate().map(|(i, l)| match l { Some(l) => (run, !first.contains(l), i), None => { run += 2; (run - 1, false, i) } }).collect();
    keys.sort();
    Some(keys.into_iter().map(|k| k.2).collect())
}
