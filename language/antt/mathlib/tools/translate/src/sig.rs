// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a constant is presented: the binders of its signature, which types bring their codes, and the shape of each proof.
//! A signature is computed once for each item and shared by all threads.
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
        if s as usize >= self.v.len() { self.v = SHAPES.read().unwrap().0.clone() }
        self.v[s as usize]
    }
    pub fn mk(&mut self, s: Shape) -> Sh {
        if let Some(&i) = self.m.get(&s) { return i }
        let mut g = SHAPES.write().unwrap();
        let n = g.0.len() as Sh;
        let i = *g.1.entry(s).or_insert(n);
        if i == n { g.0.push(s) }
        self.m.insert(s, i);
        i
    }
}

/// The kind of a parameter.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PK {
    Data,
    /// A type, or a family with so many arguments, given as its carrier and, apart, its code.
    Type { arity: u32 },
    Proof(Sh),
}
#[derive(Clone, Debug)]
pub struct Param {
    pub name: String, pub mode: Mode, pub kind: PK,
    /// The name and mode of its code, for a Type.
    pub code: String, pub code_mode: Mode,
    /// In a code that is written by hand: the mode and name, and those of its code.
    pub coded: Option<(Mode, String, Option<(Mode, String)>)>,
}
/// What the constant gives at all its parameters: a datum, a type, a proposition or a proof.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Res { Data, Former, Pred, Proof(Sh) }
#[derive(Clone, Debug)]
pub struct Sig {
    pub params: Vec<Param>,
    pub res: Res,
    /// For each parameter: whether the part "main" (or "code" and "form") takes its code, and whether the part "coded" does.
    pub takes: Vec<bool>,
    pub coded_takes: Vec<bool>,
    /// A predicate has a record.
    pub form: bool,
    /// At a use in a proof: the type parameters that get a proposition's form in this shape, where they would get El of it.
    pub forms: Vec<(usize, Sh)>,
}
impl Sig {
    /// The mode of a parameter, in the code instance or not.
    pub fn mode(&self, p: &Param, coded: bool) -> Mode { if coded && p.mode == Mode::Explicit { Mode::Implicit } else { p.mode } }
    /// A use has at least so many arguments.
    pub fn least(&self) -> usize {
        if self.res == Res::Former { return self.params.len() }
        self.params.iter().rposition(|p| p.mode != Mode::Explicit || match p.kind { PK::Data => false, PK::Proof(s) => s != EL, _ => true }).map_or(0, |k| k + 1)
    }
}

/// Native: as a theorem states it. Flat: where any two proofs must convert, as in a record: Π, ¬ and × over El and records.
/// Stored: El for these too, in other constructors, in the base, and where a Π would be too large for its record.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Style { Native, Stored, Flat }
/// The names on the command line.
pub static ASKED: OnceLock<Vec<Name>> = OnceLock::new();
/// The final theorems: those that are asked for, and Bridge.model. They stay shut, with all their codes.
pub fn shown(c: Name) -> bool { ASKED.get().unwrap().contains(&c) || show(c) == "Bridge.model" }

type Cell = Arc<OnceLock<Result<Arc<Sig>, Fail>>>;
static SIGS: LazyLock<Vec<Mutex<Map<ItemId, Cell>>>> = LazyLock::new(|| (0..64).map(|_| Default::default()).collect());
fn cell(k: ItemId) -> Cell { SIGS[k as usize % 64].lock().unwrap().entry(k).or_default().clone() }

/// A proof that Lean took out of a definition.
pub fn is_aux_proof(c: Name) -> bool {
    let s = show(c).rsplit('.').next().unwrap();
    (s.starts_with("_proof_") || s.starts_with("proof_")) && decl(c).range.is_none()
}
/// It takes the codes that its proof mentions. Other theorems take all, until prune.rs drops those that they don't use.
fn takes_by_proof(c: Name) -> bool { is_aux_proof(c) || decl(c).instance }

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
    /// p is a predicate with a record, at all its arguments.
    pub fn has_form(&mut self, p: E) -> bool {
        let (f, xs) = self.cx.spine(p);
        let Const(c, ls) = self.cx.n(f) else { return false };
        let (_, s) = self.use_sig(c, ls);
        s.res == Res::Pred && s.form && s.params.len() == xs.len()
    }
    /// The shape of a written proposition. inst: it is the type of an instance argument.
    pub fn shape_of(&mut self, p: E, style: Style, inst: bool) -> Sh {
        let p = if style != Style::Stored { self.view(p) } else { p };
        if let Pi(a, b) = self.cx.n(p) {
            if style == Style::Stored && !inst { return EL }
            let d = if self.cx.is_prop(a) { Some(if style != Style::Stored { self.shape_of(a, Style::Native, false) } else { EL }) } else { None };
            let l = self.cx.above(&[p]);
            let x = self.cx.local(l, a, 0);
            let b = self.cx.inst(b, &[x]);
            let c = self.shape_of(b, style, inst);
            if style == Style::Stored && c == EL { return EL }
            return self.sh(Shape::Pi(d, c));
        }
        let (f, xs) = self.cx.spine(p);
        let Const(c, _) = self.cx.n(f) else { return EL };
        let k = self.known.clone();
        if [k.eq, k.and, k.iff, k.or, k.not, k.exists, k.tru, k.fals].contains(&c) {
            if style == Style::Stored { return EL }
            if style == Style::Flat {
                let s = if c == k.not && xs.len() == 1 { Shape::Not(self.shape_of(xs[0], Style::Native, false)) }
                    else if c == k.and && xs.len() == 2 { Shape::And(self.shape_of(xs[0], style, false), self.shape_of(xs[1], style, false)) } else { Shape::El };
                return self.sh(s);
            }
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
                    } else { Shape::Ex(EL) }
                } else if n == 2 {
                    let (a, b) = (self.shape_of(xs[0], style, false), self.shape_of(xs[1], style, false));
                    if c == k.and { Shape::And(a, b) } else if c == k.iff { Shape::Iff(a, b) } else { Shape::Or(a, b) }
                } else { Shape::El };
            return self.sh(s);
        }
        if self.has_form(p) { self.sh(Shape::Rec) } else { EL }
    }
    /// The shape of a proof of a that a constructor holds. room: the sort of the type, if it is data. flat: it is a record.
    pub fn field_shape(&mut self, a: E, room: Option<L>, flat: bool) -> Sh {
        for style in [Style::Flat, Style::Stored] {
            if style == Style::Flat && !flat { continue }
            let s = self.shape_of(a, style, false);
            let Some(room) = room else { return s };
            if self.form_sort(s, a).is_none_or(|l| level::fits(&self.cx, l, room)) { return s }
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

    /// The item that serves c at the levels ls, and its signature as that use sees it.
    pub fn use_sig(&mut self, c: Name, ls: Ls) -> (Use, Arc<Sig>) {
        if let Some(r) = self.uses.get(&(c, ls)) { return r.clone() }
        let u = level::resolve(&mut self.cx, c, ls);
        let s = if u.uniform { self.sig_at(&u, c, ls) } else { self.sig(u.item) };
        self.uses.insert((c, ls), (u.clone(), s.clone()));
        (u, s)
    }
    pub fn sig(&mut self, item: ItemId) -> Arc<Sig> {
        let r = cell(item).get_or_init(|| self.aside(|t| t.make_sig(item)).map(Arc::new)).clone();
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
                PK::Type { arity } => PK::Type { arity },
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
        let f = self.cx.head(g);
        ms.iter().find(|m| s == EL && m.0 == f).map_or(s, |m| m.1)
    }
    /// The type parameters of c that may get a form at the levels ls, each with the place of its level among the item's.
    fn may_get_forms(&mut self, u: &Use, s: &Sig, c: Name, ls: Ls) -> Vec<(usize, usize)> {
        let own = level::own_levels(&mut self.cx, u.item);
        let zeros = level::item_const(u.item).1;
        let (g, at) = (self.cx.levels(&own), self.cx.ls(ls));
        let g = self.cx.const_type(c, g);
        let (xs, r) = self.cx.open_pis(g, 1, s.params.len());
        let mut found = vec![];
        for (i, p) in s.params.iter().enumerate() {
            if !matches!(p.kind, PK::Type { .. }) || s.takes[i] { continue }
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
            if rest.iter().all(|&a| self.only_leaves(a, xs[i])) { found.push((i, zeros[..k].iter().filter(|&&z| !z).count())) }
        }
        found
    }
    /// As use_sig, for a proof with the arguments xs: a proposition that stands for a type keeps its shape where the item allows it.
    pub fn use_sig_at(&mut self, c: Name, ls: Ls, xs: &[E]) -> (Use, Arc<Sig>) {
        let (mut u, s) = self.use_sig(c, ls);
        if !u.uniform || crate::lines::OFF.get() { return (u, s) }
        let may = match self.may_form.get(&(c, ls)) { Some(m) => m.clone(), None => { let m = self.may_get_forms(&u, &s, c, ls); self.may_form.insert((c, ls), m.clone()); m } };
        let (mut forms, mut levels, t) = (vec![], u.alevels.split(", ").map(String::from).collect::<Vec<_>>(), self.cx.const_type(c, ls));
        for (i, k) in may {
            let (PK::Type { arity }, true) = (s.params[i].kind, i < xs.len()) else { continue };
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
            if h != EL && lams.1 >= arity { forms.push((i, h)); levels[k] = self.form_lev(h, b) }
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
                    Const(c, _) => xs.len() == 2 && ["Nat.pow", "Nat.mul", "Nat.add"].contains(&show(c)) || xs.len() == 6 && ["HPow.hPow", "HMul.hMul", "HAdd.hAdd"].contains(&show(c)) && self.cx.head_const(xs[2]) == Some(self.known.nat),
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
    /// most: the number of binders, for a row of the base.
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
        let style = if proof && !aux && native { Style::Native } else { Style::Stored };
        // a constructor's fields are stored, but for those of an inductive predicate or of a proposition of the base
        let fields_from = match &d.kind {
            Kind::Ctor { ind, params, .. } if !proof || most == usize::MAX && matches!(&decl(*ind).kind, Kind::Ind(i) if i.structure_like()) => *params,
            _ => usize::MAX,
        };
        let explicit = bs.iter().any(|b| matches!(b.1, Bi::Implicit | Bi::Strict)) && self.apart(|s| s.large_number(t)).unwrap_or(true);
        let (xs, r) = self.cx.open_pis(t, 1, n);
        let record = matches!(&d.kind, Kind::Ctor { ind, .. } if matches!(&decl(*ind).kind, Kind::Ind(i) if i.structure_like()))
            && (!proof || xs[fields_from.min(xs.len())..].iter().all(|&x| { let a = self.cx.local_type(x); self.cx.is_prop(a) }));
        let room = (fields_from != usize::MAX && !proof).then(|| self.cx.sort_of(r));
        let flat = if most == usize::MAX { Style::Flat } else { Style::Stored };
        let mut params: Vec<Param> = vec![];
        let mut taken: Set<String> = level::level_params(item).into_iter().collect();
        let mut k = 0;
        for (i, &x) in xs.iter().enumerate() {
            let a = self.cx.local_type(x);
            let (raw, bi) = (show(bs[i].0), bs[i].1);
            let mode = match bi { Bi::Explicit => Mode::Explicit, Bi::Inst => Mode::Inst, _ if explicit => Mode::Explicit, _ => Mode::Implicit };
            let kind = match self.family(a) {
                Some((arity, l)) if !self.cx.is_zero(l) && i < fields_from => PK::Type { arity },
                Some(_) => PK::Data,
                None => if self.cx.is_prop(a) { PK::Proof(if i >= fields_from { self.field_shape(a, room, record) } else { self.shape_of(a, if style == Style::Stored { flat } else { style }, bi == Bi::Inst) }) } else { PK::Data },
            };
            let plain = raw.is_empty() || raw.starts_with('_') || raw.starts_with("inst") || raw == "[anonymous]";
            let mut name = if !plain { names().param(raw) } else if mode == Mode::Inst { k += 1; names().param(&format!("i{k}")) } else { names().param(if matches!(kind, PK::Proof(_)) { "h" } else { "a" }) };
            while !taken.insert(name.clone()) { name = names().param(&format!("{name}'")) }
            params.push(Param { name, mode, kind, code: String::new(), code_mode: Mode::Inst, coded: None });
        }
        for p in &mut params {
            if let PK::Type { .. } = p.kind {
                let mut name = names().param(&format!("c{}", p.name));
                while !taken.insert(name.clone()) { name = names().param(&format!("{name}'")) }
                p.code = name;
            }
        }
        let res = if proof { Res::Proof(self.shape_of(r, if aux { flat } else { style }, false)) }
            else if let Sort(l) = self.cx.n(r) { if self.cx.is_zero(l) { Res::Pred } else { Res::Former } } else { Res::Data };
        let all: Vec<bool> = params.iter().map(|p| matches!(p.kind, PK::Type { .. })).collect();
        Sig { params, res, takes: all.clone(), coded_takes: all, form: res == Res::Pred, forms: vec![] }
    }
    fn make_sig(&mut self, item: ItemId) -> Sig {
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
            s.form = crate::base::row(item, "form").is_some();
            return s;
        }
        match decl(c).kind {
            Kind::Ind(_) | Kind::Ctor { .. } | Kind::Rec(_) => crate::ind::takes(self, item, &mut s),
            Kind::Thm(_) | Kind::Def(..) | Kind::Opaque(_) => {
                if matches!(s.res, Res::Proof(_)) && !takes_by_proof(c) { return s }
                // where the body can't be translated, all codes are taken
                if let Ok((a, b)) = attempt(|| self.body_takes(item, &s)) { (s.takes, s.coded_takes) = (a, b) }
            }
            _ => {}
        }
        s
    }
}
