// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Inductive types: records, data types and impredicative predicates, with constructors, recursors and codes.
use crate::env::*;
use crate::fail;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Class { Record, PropRecord, Data, Pred }
/// A type of the block; the local x stands for it at the parameters.
struct Fam { c: Name, x: E, idx: Vec<E>, sort: L }
#[derive(Clone)]
struct RecField { fam: usize, ys: Vec<E>, idx: Vec<E> }
/// ty: at the parameters, over the locals of the families.
struct Con { c: Name, fam: usize, ty: E, fields: Vec<E>, recs: Vec<Option<RecField>>, idx: Vec<E> }
struct Block { ls: Ls, ps: Vec<E>, fams: Vec<Fam>, cons: Vec<Con>, class: Class, top: u32 }

fn ind(c: Name) -> &'static Ind { if let Kind::Ind(i) = &decl(c).kind { i } else { fail!("ind", "{} is no inductive type", show(c)) } }
/// The label of field i of a structure.
pub fn label(item: ItemId, i: usize) -> String { crate::names::field(level::item_const(item).0, i) }

fn part_of_field(i: usize) -> &'static str {
    static PARTS: std::sync::LazyLock<Vec<String>> = std::sync::LazyLock::new(|| (0..64).map(|i| format!("proj{i}")).collect());
    &PARTS[i]
}
/// Field i of v : w, where w is a recursive structure at its parameters, and so no record.
pub fn project(tr: &mut Tr, v: A, w: E, i: usize) -> Option<A> {
    let (f, xs) = tr.cx.spine(w);
    let Const(c, ls) = tr.cx.n(f) else { return None };
    if ind(c).structure_like() { return None }
    let (u, s) = tr.use_sig(c, ls);
    let (g, t) = (tr.global(&u, part_of_field(i)), tr.cx.const_type(c, ls));
    let g = tr.telescope(g, t, &s, &s.takes, &xs, false).0;
    Some(tr.l.o.app(g, v))
}

/// The part of the module of a twin without η, at the parameters of its type w. first: a level in front.
pub fn made(tr: &mut Tr, w: E, part: &str, codes: bool, first: &str) -> Option<A> {
    let (f, xs) = tr.cx.spine(w);
    let Const(c, ls) = tr.cx.n(f) else { return None };
    crate::base::made(c)?;
    let (u, s) = tr.use_sig(c, ls);
    crate::base::made(u.item)?;
    if crate::base::view(u.item) {
        if matches!(part, "eta" | "mk") { return None }
        let here = decl(level::item_mask(tr.l.item).0).module;
        if let Some(p) = crate::inst::projection(c, 1).filter(|&p| part == "law" && crate::base::view_labels(u.item).is_some() && decl(p).module != here) {
            let ((u, s), t) = (tr.use_sig(p, ls), tr.cx.const_type(p, ls));
            let g = tr.global(&u, "main");
            return Some(tr.telescope(g, t, &s, &s.takes, &xs, false).0)
        }
        if let Some(own) = ["store", "law"].into_iter().find(|&p| p == part) { let (g, t) = (tr.global(&u, own), tr.cx.const_type(c, ls)); return Some(tr.telescope(g, t, &s, &vec![false; xs.len()], &xs, true).0) }
    }
    let part = part.trim_start_matches('.');
    let (g, t) = (tr.l.o.global(&crate::base::made_name(c, part), &[first, &u.alevels].into_iter().filter(|l| !l.is_empty()).collect::<Vec<_>>().join(", ")), tr.cx.const_type(c, ls));
    Some(tr.telescope(g, t, &s, &vec![codes; xs.len()], &xs, true).0)
}

/// The member of a view with this datum and this stored law.
pub fn viewed(tr: &mut Tr, t: ItemId, x: A, h: A) -> A { match crate::base::view_labels(t) { Some(l) => record(tr, &l.map(String::from), &[x, h]), None => tr.l.o.tuple(&[x, h]) } }
/// A predicate whose code is the truth of a data family: its recursive premises are finitary, and it eliminates into Prop alone.
pub fn as_data(c: Name) -> bool {
    let Kind::Ind(i) = &decl(c).kind else { return false };
    !i.reflexive && i.nested == 0 && env().former(decl(c).ty) != Some(true) && crate::base::all(c).is_empty() && crate::base::twin(c).is_none()
        && find(&format!("{}.rec", show(c))).is_some_and(|r| decl(r).levels.len() == decl(c).levels.len())
}

/// Proofs take such a predicate apart by its family's elim, through the parts open and close.
pub fn by_family(c: Name) -> bool {
    as_data(c) && ind(c).all.len() == 1 && env().former(decl(c).ty) == Some(false)
}
/// For each constructor of the family, the tags of its fields; None for a recursive one.
pub fn family_tags(tr: &mut Tr, item: ItemId) -> Option<Vec<Vec<Option<u32>>>> {
    let s = tr.sig(item);
    tr.apart(|tr| {
        let (c, ls) = tr.own(item);
        let t = tr.cx.const_type(c, ls);
        let (xs, _) = tr.open_sig(t, &s);
        let b = open_block(tr, c, ls, &xs[..ind(c).params], xs.len() as u32 + 1);
        b.cons.iter().map(|k| k.fields.iter().zip(&k.recs).map(|(&x, r)| r.is_none().then(|| tr.cx.tag(x))).collect()).collect()
    }).ok()
}

/// a with terms for variables. The terms' variables are bound by no binder of a whose scope names the keys.
pub fn subst(o: &mut Out, a: A, m: &Map<V, A>) -> A {
    o.replaced.extend(m.keys());
    fn under(o: &mut Out, v: V, b: A, m: &Map<V, A>, seen: &mut Map<A, A>) -> A {
        if !m.contains_key(&v) { return go(o, b, m, seen) }
        let mut m = m.clone();
        m.remove(&v);
        go(o, b, &m, &mut Map::default())
    }
    fn list(o: &mut Out, l: List, m: &Map<V, A>, seen: &mut Map<A, A>) -> List {
        let xs: Vec<A> = o.lists[l as usize].clone().into_iter().map(|x| go(o, x, m, seen)).collect();
        o.list(&xs)
    }
    fn go(o: &mut Out, a: A, m: &Map<V, A>, seen: &mut Map<A, A>) -> A {
        if let Some(&r) = seen.get(&a) { return r }
        let n = match o.n(a) {
            AN::Var(v) => return m.get(&v).copied().unwrap_or(a),
            AN::App(f, x) => {
                let (g, x) = (go(o, f, m, seen), go(o, x, m, seen));
                AN::App(g, x)
            }
            AN::Named(f, k, s, x) => { let f = go(o, f, m, seen); AN::Named(f, k, s, go(o, x, m, seen)) }
            AN::Lam(v, b) => AN::Lam(v, under(o, v, b, m, seen)),
            AN::Pi(k, v, t, b) => { let t = go(o, t, m, seen); AN::Pi(k, v, t, under(o, v, b, m, seen)) }
            AN::Sigma(v, t, b) => { let t = go(o, t, m, seen); AN::Sigma(v, t, under(o, v, b, m, seen)) }
            AN::Let(v, t, e, b) => { let t = if t == NONE { t } else { go(o, t, m, seen) }; let e = go(o, e, m, seen); AN::Let(v, t, e, under(o, v, b, m, seen)) }
            AN::Ann(t, e) => { let t = go(o, t, m, seen); AN::Ann(t, go(o, e, m, seen)) }
            AN::Proj(x, l) => AN::Proj(go(o, x, m, seen), l),
            AN::Record(l, xs) => AN::Record(l, list(o, xs, m, seen)),
            AN::Tuple(xs) => AN::Tuple(list(o, xs, m, seen)),
            AN::Coe(v, l) => {
                let mut xs = o.lists[l as usize].clone();
                for k in 0..4 { xs[k] = if k == 2 { under(o, v, xs[k], m, seen) } else { go(o, xs[k], m, seen) } }
                AN::Coe(v, o.list(&xs))
            }
            AN::Unfold(k, e) => AN::Unfold(k, go(o, e, m, seen)),
            AN::Elim(x, ms, cs) => { let x = go(o, x, m, seen); let ms = list(o, ms, m, seen); AN::Elim(x, ms, list(o, cs, m, seen)) }
            AN::Case(c, s, b) => AN::Case(c, s, go(o, b, m, seen)),
            AN::Raw(s, xs) => AN::Raw(s, list(o, xs, m, seen)),
            AN::Mark(k, e) => AN::Mark(k, go(o, e, m, seen)),
            AN::TLam(v, t, b) => { let t = go(o, t, m, seen); AN::TLam(v, t, under(o, v, b, m, seen)) }
            n => n,
        };
        let r = o.mk(n);
        seen.insert(a, r);
        r
    }
    if m.is_empty() { a } else { go(o, a, m, &mut Map::default()) }
}

fn mentions(cx: &Cx, e: E, xs: &[E]) -> bool {
    let (low, mut todo, mut seen) = (cx.level(xs[0]), vec![e], Set::default());
    while let Some(e) = todo.pop() {
        if cx.level(e) < low || !seen.insert(e) { continue }
        if xs.contains(&e) { return true }
        cx.n(e).map(|x, _| { todo.push(x); x });
    }
    false
}
/// e with the locals xs for the types of the block at their np parameters.
fn replace(cx: &mut Cx, e: E, all: &[Name], np: usize, xs: &[E], seen: &mut Map<E, E>) -> E {
    if let Some(&r) = seen.get(&e) { return r }
    let r = match cx.n(e) {
        App(..) | Const(..) => {
            let (f, ys) = cx.spine(e);
            let k = if let Const(c, _) = cx.n(f) { all.iter().position(|&t| t == c) } else { None };
            let (g, from) = match k {
                Some(k) => { if ys.len() < np { fail!("ind", "a type lacks its parameters") } (xs[k], np) }
                None => (if let Const(..) = cx.n(f) { f } else { replace(cx, f, all, np, xs, seen) }, 0),
            };
            let ys: Vec<E> = ys[from..].iter().map(|&y| replace(cx, y, all, np, xs, seen)).collect();
            cx.apps(g, &ys)
        }
        n => { let m = n.map(|x, _| replace(cx, x, all, np, xs, seen)); cx.remk(e, m) }
    };
    seen.insert(e, r);
    r
}
/// The type of c behind its parameters.
fn at_params(tr: &mut Tr, c: Name, ls: Ls, ps: &[E]) -> E {
    let mut t = tr.cx.const_type(c, ls);
    for _ in ps { let Pi(_, b) = tr.cx.n(t) else { fail!("ind", "hidden parameters") }; t = b }
    tr.cx.inst(t, ps)
}
/// A local at this level or above, named as the binder b.
fn local_at(tr: &mut Tr, b: E, level: u32, ty: E, tag: u32) -> E {
    let z = tr.cx.lzero();
    let s = tr.cx.mk(Sort(z));
    let floor = tr.cx.local(level - 1, s, DATA);
    tr.fresh(b, ty, tag, &[floor])
}
/// The block of t at the levels ls and the parameters ps, with locals from the level base on.
fn open_block(tr: &mut Tr, t: Name, ls: Ls, ps: &[E], base: u32) -> Block {
    let all = &ind(t).all;
    let m = all.len() as u32;
    let (mut fams, mut top) = (vec![], base + m);
    for (j, &c) in all.iter().enumerate() {
        let (mut r, mut idx) = (at_params(tr, c, ls, ps), vec![]);
        let sort = loop {
            match tr.cx.n(r) {
                Pi(a, b) => { let g = tr.first_tag(a); let y = local_at(tr, r, top, a, g); top = tr.cx.level(y) + 1; idx.push(y); r = tr.cx.inst(b, &[y]) }
                Sort(l) => break l,
                _ => { let w = tr.cx.whnf(r); if w == r { fail!("ind", "no sort") } r = w }
            }
        };
        let ty = tr.cx.bind(Pi, &idx, r);
        let x = tr.cx.local(base + j as u32, ty, if tr.cx.is_zero(sort) { DATA } else { UNBUNDLED });
        fams.push(Fam { c, x, idx, sort });
    }
    let prop = tr.cx.is_zero(fams[0].sort);
    let xs: Vec<E> = fams.iter().map(|f| f.x).collect();
    let like = ind(t).structure_like();
    let (mut cons, mut proofs) = (vec![], true);
    for (j, &c) in all.iter().enumerate() {
        for &k in &ind(c).ctors {
            let ty = at_params(tr, k, ls, ps);
            let ty = replace(&mut tr.cx, ty, all, ps.len(), &xs, &mut Map::default());
            let (mut r, mut fields, mut recs) = (ty, vec![], vec![]);
            while let Pi(a, b) = tr.cx.n(r) {
                let (mut a, mut rec) = (a, None);
                if mentions(&tr.cx, a, &xs) {
                    let (mut u, mut ys, mut l) = (a, vec![], top + 1);
                    loop {
                        if let Pi(d, e) = tr.cx.n(u) {
                            let g = tr.first_tag(d);
                            let y = local_at(tr, u, l, d, g);
                            l = tr.cx.level(y) + 1;
                            ys.push(y);
                            u = tr.cx.inst(e, &[y]);
                            continue;
                        }
                        let (h, idx) = tr.cx.spine(u);
                        if let Some(fam) = xs.iter().position(|&x| x == h) { rec = Some(RecField { fam, ys: ys.clone(), idx }); break }
                        let w = tr.cx.whnf(u);
                        if w == u { fail!("nested", "{}", show(k)) }
                        u = w;
                    }
                    if !prop { a = tr.cx.bind(Pi, &ys, u) }
                }
                let proof = tr.cx.is_prop(a);
                proofs &= proof;
                let g = if !proof { DATA } else if prop && as_data(t) { proof_tag(if rec.is_some() { EL } else { tr.shape_of(a, Style::Native, false) }) } else if prop && !like { proof_tag(EL) } else { proof_tag(tr.stored_shape(a, Some(fams[0].sort), like)) };
                let x = local_at(tr, r, top, a, g);
                top = tr.cx.level(x) + 1;
                if let Some(f) = &rec { top = top.max(tr.cx.above(&f.ys)) }
                fields.push(x);
                recs.push(rec);
                r = tr.cx.inst(b, &[x]);
            }
            cons.push(Con { c: k, fam: j, ty, fields, recs, idx: tr.cx.spine(r).1 });
        }
    }
    let class = match (prop, like) { (false, true) => Class::Record, (false, false) => Class::Data, (true, true) if proofs && !as_data(t) => Class::PropRecord, _ => Class::Pred };
    Block { ls, ps: ps.to_vec(), fams, cons, class, top }
}
fn item_at(tr: &mut Tr, c: Name, ls: Ls) -> ItemId { level::resolve(&mut tr.cx, c, ls).item }
fn new_var(tr: &mut Tr, hint: &str) -> (V, A) { let v = tr.l.o.new_var(hint, 0); (v, tr.l.o.var(v)) }
fn slot(item: ItemId, name: String, kind: &'static str, binders: Vec<Binder>, result: A, body: Body) -> Slot {
    Slot { name, lean: show(level::item_const(item).0).into(), kind, levels: level::level_params(item), binders, result, body, abbrev: false, instance: false, unfolding: vec![], mutual: 0 }
}
fn pis(tr: &mut Tr, xs: &[E], mut r: A) -> A {
    for &x in xs.iter().rev() { let (t, v) = (tr.local_ty(x, false), tr.v(x, false)); r = tr.l.o.mk(AN::Pi(Mode::Explicit, v, t, r)) }
    r
}
fn vars(tr: &mut Tr, xs: &[E]) -> Vec<V> { xs.iter().map(|&x| tr.v(x, false)).collect() }
fn record(tr: &mut Tr, labels: &[String], xs: &[A]) -> A {
    let ls: Vec<Sym> = labels.iter().map(|l| tr.l.o.sym(l)).collect();
    let (ls, xs) = (tr.l.o.list(&ls), tr.l.o.list(xs));
    tr.l.o.mk(AN::Record(ls, xs))
}
/// Indices are first-class, and explicit if asked.
fn plain_indices(s: &mut Sig, from: usize, to: usize, explicit: bool) {
    for i in from..to.min(s.params.len()) {
        let p = &mut s.params[i];
        if explicit { p.mode = Mode::Explicit }
        p.kind = if let PK::Proof(_) = p.kind { PK::Proof(EL) } else { PK::Data };
        s.takes[i] = false;
        s.coded_takes[i] = false;
    }
}
/// Π into El, with El for bound proofs.
fn flat_shape(tr: &mut Tr, t: E) -> Sh {
    let Pi(a, b) = tr.cx.n(t) else { return EL };
    let d = tr.cx.is_prop(a).then_some(EL);
    let x = tr.fresh(t, a, DATA, &[t]);
    let b = tr.cx.inst(b, &[x]);
    let c = flat_shape(tr, b);
    tr.sh(Shape::Pi(d, c))
}

// Codes

/// A type with its code and level, over the variables of the fields.
#[derive(Clone)]
struct Ty { v: V, ty: A, code: A, lev: String, sort: L }
#[derive(Clone)]
enum FieldA { Data(Ty), Law(V, A, L, String), Rec { v: V, fam: usize, ys: Vec<Ty>, idx: Vec<A> } }
impl FieldA { fn v(&self) -> V { match self { FieldA::Data(t) => t.v, FieldA::Law(v, ..) | FieldA::Rec { v, .. } => *v } } }
fn coded_ty(tr: &mut Tr, x: E) -> Ty { let t = tr.cx.local_type(x); Ty { v: tr.v(x, false), ty: tr.ty(t), code: tr.code(t), lev: tr.alev(t), sort: data_sort(tr, t) } }
/// The sort of t, and 1 for a proposition.
fn data_sort(tr: &mut Tr, t: E) -> L { let l = tr.cx.sort_of(t); if tr.cx.is_zero(l) { tr.cx.lsucc(l) } else { l } }
/// The indices of x at idx, as terms.
fn index_terms(tr: &mut Tr, x: E, idx: &[E]) -> Vec<A> {
    let e = tr.cx.apps(x, idx);
    let (mut a, mut r) = (tr.ty(e), vec![]);
    while let AN::App(f, y) = tr.l.o.n(a) { r.push(y); a = f }
    r.reverse();
    r
}
fn fields_of(tr: &mut Tr, b: &Block, k: &Con) -> Vec<FieldA> {
    k.fields.iter().zip(&k.recs).map(|(&x, r)| match r {
        Some(r) => FieldA::Rec { v: tr.v(x, false), fam: r.fam, ys: r.ys.iter().map(|&y| coded_ty(tr, y)).collect(), idx: index_terms(tr, b.fams[r.fam].x, &r.idx) },
        None if tr.cx.tag(x) > 1 => { let (l, lev) = law_level(tr, x); FieldA::Law(tr.v(x, false), tr.local_ty(x, false), l, lev) }
        None => FieldA::Data(coded_ty(tr, x)),
    }).collect()
}
/// The indices of a family as one type.
struct Bundle { ty: A, code: A, lev: String, n: usize }
fn bundle(tr: &mut Tr, idx: &[E]) -> Bundle {
    let ts: Vec<Ty> = idx.iter().map(|&y| coded_ty(tr, y)).collect();
    sigma(tr, &ts)
}
fn sigma(tr: &mut Tr, ts: &[Ty]) -> Bundle {
    let Some(last) = ts.last() else { return Bundle { ty: NONE, code: NONE, lev: String::new(), n: 0 } };
    let (mut ty, mut code, mut l) = (last.ty, last.code, last.sort);
    for k in (0..ts.len() - 1).rev() {
        let (t, ls) = (&ts[k], format!("{}, {}", ts[k].lev, level::alevel(&tr.cx, l)));
        let (f, g) = (tr.l.o.lam(t.v, ty), tr.l.o.lam(t.v, code));
        code = tr.l.o.call("Σ_coded'", &ls, &[t.ty, f, t.code, g]);
        ty = tr.l.o.mk(AN::Sigma(t.v, t.ty, ty));
        l = tr.cx.lmk(LN::Max(t.sort, l));
    }
    Bundle { ty, code, lev: level::alevel(&tr.cx, l), n: ts.len() }
}
fn nest(o: &mut Out, xs: &[A]) -> A { let (&l, r) = xs.split_last().unwrap(); r.iter().rev().fold(l, |t, &x| o.tuple(&[x, t])) }
fn parts(o: &mut Out, mut w: A, n: usize) -> Vec<A> {
    let mut r = vec![];
    for k in 0..n { if k + 1 == n { r.push(w) } else { r.push(o.proj(w, "0")); w = o.proj(w, "1") } }
    r
}
struct Codes { tau: String, above: String, heads: Vec<A>, bundles: Vec<Bundle>, i: (V, A) }
impl Codes {
    /// The code of the fields, which m gives; hyps has the codes below the recursive ones.
    fn chain(&self, o: &mut Out, fs: &[FieldA], m: &Map<V, A>, hyps: &Map<V, A>) -> A {
        let mut xs = vec![];
        for f in fs {
            match f {
                FieldA::Law(..) => {}
                FieldA::Data(t) => {
                    let x = o.var(t.v);
                    let r = o.call("ind_field", &format!("{}, {}", t.lev, self.tau), &[t.ty, t.code, x]);
                    xs.push(subst(o, r, m))
                }
                FieldA::Rec { v, ys, .. } => {
                    let vs: Vec<A> = ys.iter().map(|y| o.var(y.v)).collect();
                    let mut r = o.apps(hyps[v], &vs);
                    for y in ys.iter().rev() { let g = o.lam(y.v, r); r = o.call("ind_branches", &format!("{}, {}", y.lev, self.tau), &[y.ty, y.code, g]) }
                    xs.push(subst(o, r, m))
                }
            }
        }
        let Some((&l, r)) = xs.split_last() else { return o.global("ind_nil", &self.tau) };
        r.iter().rev().fold(l, |t, &x| o.call("ind_pair", &self.tau, &[x, t]))
    }
    fn line(&self, o: &mut Out, a: A, m: &Map<V, A>) -> A { let a = subst(o, a, m); o.lam(self.i.0, a) }
    fn family(&self, o: &mut Out, j: usize) -> (V, A) {
        let w = o.new_var("w", 0);
        let x = o.var(w);
        let ps = parts(o, x, self.bundles[j].n);
        (w, o.apps(self.heads[j], &ps))
    }
    fn total(&self, o: &mut Out, j: usize) -> A { let (w, f) = self.family(o, j); o.mk(AN::Sigma(w, self.bundles[j].ty, f)) }
    fn refit(&self, o: &mut Out, j: usize, line: A, x: A, y: A, e: A) -> A { self.fiber(o, j, "ind_refit", line, x, y, e) }
    fn fiber(&self, o: &mut Out, j: usize, by: &str, line: A, x: A, y: A, e: A) -> A {
        let (b, (w, f)) = (&self.bundles[j], self.family(o, j));
        let f = o.lam(w, f);
        o.call(by, &format!("{}, {}", b.lev, self.tau), &[b.ty, b.code, f, line, x, y, e])
    }
    /// The path between two recursive fields, below their binders from k on.
    fn below(&self, o: &mut Out, f: &FieldA, k: usize, (x, y, hyp, q): (A, A, A, A), mi: &Map<V, A>, m1: &Map<V, A>) -> A {
        let FieldA::Rec { fam, ys, idx, .. } = f else { unreachable!() };
        if k == ys.len() {
            let mut args: Vec<A> = idx.iter().map(|&a| subst(o, a, m1)).collect();
            args.extend([y, q]);
            let r = o.apps(hyp, &args);
            if idx.is_empty() { return r }
            let l = nest(o, idx);
            let l = self.line(o, l, mi);
            return self.refit(o, *fam, l, x, y, r);
        }
        let t = &ys[k];
        let mut rest = o.apps(self.heads[*fam], idx);
        for z in ys[k + 1..].iter().rev() { rest = o.mk(AN::Pi(Mode::Explicit, z.v, z.ty, rest)) }
        let rest = o.lam(t.v, rest);
        let (c, d, cc) = (self.line(o, t.ty, mi), self.line(o, rest, mi), self.line(o, t.code, mi));
        let (lv, qv, ls) = (o.new_var("l", 0), o.new_var("q", 0), format!("{}, {}", t.lev, self.tau));
        let (l, q2, d0, d1) = (o.var(lv), o.var(qv), o.mk(AN::Dim(0)), o.mk(AN::Dim(1)));
        let (l0, l1, li) = (o.app(l, d0), o.app(l, d1), o.app(l, self.i.1));
        let (mut mi, mut m1) = (mi.clone(), m1.clone());
        mi.insert(t.v, li);
        m1.insert(t.v, l1);
        let next = (o.app(x, l0), o.app(y, l1), o.app(hyp, l0), q2);
        let r = self.below(o, f, k + 1, next, &mi, &m1);
        let (e, blank) = (o.call("ind_branches_path", &ls, &[c, cc, q, l]), o.global("_", ""));
        let r = o.mk(AN::Let(qv, blank, e, r));
        let r = o.lam(lv, r);
        o.call("ind_fun_path", &ls, &[c, d, x, y, r])
    }
    /// From p, an equation of two chains, the path that 'end' makes of the fields' lines.
    fn paths(&self, o: &mut Out, fs: &[FieldA], m0: &Map<V, A>, m1: &Map<V, A>, hyps: &Map<V, A>, mut p: A, end: impl FnOnce(&mut Out, &Map<V, A>) -> A) -> A {
        let (mut mi, mut lets): (Map<V, A>, Vec<(V, A)>) = Default::default();
        let mut left = fs.iter().filter(|f| !matches!(f, FieldA::Law(..))).count();
        for f in fs {
            let v = f.v();
            let (x, y) = (m0.get(&v).copied().unwrap_or_else(|| o.var(v)), m1[&v]);
            let e = if let FieldA::Law(_, t, _, lev) = f {
                let l = subst(o, *t, &mi);
                if l == *t { mi.insert(v, x); continue }
                let l = o.lam(self.i.0, l);
                o.call("ind_law", lev, &[l, x])
            } else {
                left -= 1;
                let q = if left == 0 { p } else {
                    let (q, r, w) = (o.call("ind_fst", &self.tau, &[p]), o.call("ind_snd", &self.tau, &[p]), o.new_var("p", 0));
                    lets.push((w, r));
                    p = o.var(w);
                    q
                };
                if let FieldA::Data(t) = f {
                    let (a, c) = (self.line(o, t.ty, &mi), self.line(o, t.code, &mi));
                    o.call("ind_field_path", &format!("{}, {}", t.lev, self.tau), &[a, c, x, y, q])
                } else { self.below(o, f, 0, (x, y, hyps[&v], q), &mi, m1) }
            };
            let w = o.new_var("e", 0);
            lets.push((w, e));
            let e = o.var(w);
            mi.insert(v, o.app(e, self.i.1));
        }
        let r = end(o, &mi);
        let (r, blank) = (o.lam(self.i.0, r), o.global("_", ""));
        lets.iter().rev().fold(r, |r, &(w, e)| o.mk(AN::Let(w, blank, e, r)))
    }
    /// What the code tells apart: x at is and y at js, of the family j.
    fn goal(&self, o: &mut Out, j: usize, vcode: A, trees: bool, (is, x): (&[A], A), (js, y): (&[A], A)) -> A {
        let (u, a, b) = (o.global("V⁰", &self.tau), o.apps(vcode, is), o.apps(vcode, js));
        let (a, b) = (o.app(a, x), o.app(b, y));
        let mut from = o.call("Path", &self.above, &[u, a, b]);
        if trees { from = o.call("Prf", &self.above, &[from]) }
        let to = if is.is_empty() { o.call(if trees { "Id" } else { "Path" }, &self.tau, &[self.heads[j], x, y]) } else {
            let (t, i, k) = (self.total(o, j), nest(o, is), nest(o, js));
            let (x, y) = (o.tuple(&[i, x]), o.tuple(&[k, y]));
            o.call(if trees { "Id" } else { "Path" }, &self.tau, &[t, x, y])
        };
        let v = o.blank();
        o.mk(AN::Pi(Mode::Explicit, v, from, to))
    }
}
/// Can a closed tree of constructors have this type? Then its code's inj computes.
fn has_trees(tr: &mut Tr, c: Name) -> bool {
    static KNOWN: std::sync::LazyLock<std::sync::Mutex<Map<Name, bool>>> = std::sync::LazyLock::new(Default::default);
    let d = ind(c);
    if d.reflexive { return false }
    if !d.structure_like() { return true }
    if let Some(&r) = KNOWN.lock().unwrap().get(&c) { return r }
    if !tr.cx.side { return tr.aside(|t| has_trees(t, c)).unwrap_or_else(|f| std::panic::resume_unwind(Box::new(f))) }
    let (_, ls) = tr.own(d.ctors[0]);
    let t = tr.cx.const_type(d.ctors[0], ls);
    let (xs, _) = tr.cx.open_pis(t, 1, usize::MAX);
    let r = xs[d.params..].iter().all(|&x| {
        let t = tr.cx.local_type(x);
        if tr.cx.is_prop(t) { return true }
        let w = tr.cx.quiet(|cx| cx.whnf(t));
        match tr.cx.n(tr.cx.head(w)) {
            Pi(..) | Sort(_) => false,
            Const(k, _) => match decl(k).kind { Kind::Ind(_) => has_trees(tr, k), Kind::Quot | Kind::Axiom | Kind::Opaque(_) => false, _ => true },
            _ => true,
        }
    });
    KNOWN.lock().unwrap().insert(c, r);
    r
}
/// The fields of a constructor for an inj that computes: those that go into one Σ-type, which are the data and the proofs that they name.
struct Kept { vs: Vec<V>, all: Bundle }
fn kept(tr: &mut Tr, fs: &[FieldA]) -> Kept {
    let (mut ts, mut named): (Vec<Ty>, Set<V>) = Default::default();
    for f in fs.iter().rev() {
        let t = match f {
            FieldA::Data(t) => t.clone(),
            &FieldA::Law(v, ty, sort, ref lev) if named.contains(&v) => {
                let o = &mut tr.l.o;
                let (a, b) = (o.new_var("a", 0), o.new_var("_", 0));
                let x = o.var(a);
                let h = o.call("same_refl", lev, &[ty, x]);
                let h = o.lams(&[a, b], h);
                Ty { v, ty, code: o.call("same_law", lev, &[ty, h]), lev: lev.clone(), sort }
            }
            _ => continue,
        };
        named.extend(tr.l.o.variables(&[t.ty, t.code]));
        ts.push(t);
    }
    ts.reverse();
    Kept { vs: ts.iter().map(|t| t.v).collect(), all: sigma(tr, &ts) }
}
impl Codes {
    fn tuple(&self, o: &mut Out, k: &Kept, m: &Map<V, A>) -> A { let xs: Vec<A> = k.vs.iter().map(|&v| m[&v]).collect(); nest(o, &xs) }
    fn tree_chain(&self, o: &mut Out, fs: &[FieldA], k: &Kept, m: &Map<V, A>, hyps: &Map<V, A>) -> A {
        let mut xs = vec![];
        if k.all.n > 0 { let t = self.tuple(o, k, m); xs.push(o.call("ind_field", &format!("{}, {}", k.all.lev, self.tau), &[k.all.ty, k.all.code, t])) }
        xs.extend(fs.iter().filter_map(|f| hyps.get(&f.v())));
        let Some((&l, r)) = xs.split_last() else { return o.global("ind_nil", &self.tau) };
        r.iter().rev().fold(l, |t, &x| o.call("ind_pair", &self.tau, &[x, t]))
    }
    /// Id t x (made at m1), where x is 'made' at m0 and p equates their chains.
    fn same(&self, o: &mut Out, fs: &[FieldA], k: &Kept, (t, x, made): (A, A, A), m0: &Map<V, A>, m1: &Map<V, A>, hyps: &Map<V, A>, mut p: A) -> A {
        let recs: Vec<(V, usize, &[A])> = fs.iter().filter_map(|f| if let FieldA::Rec { v, fam, idx, .. } = f { Some((*v, *fam, &idx[..])) } else { None }).collect();
        let (n, blank) = (recs.len() + (k.all.n > 0) as usize, o.global("_", ""));
        let (mut qs, mut lets) = (vec![], vec![]);
        for i in 0..n {
            if i + 1 == n { qs.push(p); break }
            qs.push(o.call("first_of", "", &[p]));
            let (r, w) = (o.call("rest_of", "", &[p]), o.new_var("p", 0));
            if i + 2 == n { p = r } else { lets.push((w, r)); p = o.var(w) }
        }
        let goal = |o: &mut Out, m: &Map<V, A>| { let y = subst(o, made, m); o.call("Id", &self.tau, &[t, x, y]) };
        // what moves with the kept fields: proofs, and recursive fields with what is known of them
        let (mut moved, mut zs): (Set<V>, Vec<(A, V, A)>) = (k.vs.iter().copied().collect(), vec![]);
        let (mut m, mut known) = (m1.clone(), vec![]);
        for f in fs {
            let (v, ty) = match f { &FieldA::Law(v, ty, ..) => (v, ty), FieldA::Rec { v, fam, idx, .. } => (*v, o.apps(self.heads[*fam], idx)), _ => continue };
            let moves = !moved.contains(&v) && o.variables(&[ty]).iter().any(|u| moved.contains(u));
            if moves {
                let z = o.new_var("h", 0);
                moved.insert(v);
                zs.push((m1[&v], z, ty));
                m.insert(v, o.var(z));
            }
            let FieldA::Rec { fam, idx, .. } = f else { continue };
            let mut args: Vec<A> = idx.iter().map(|&a| subst(o, a, m1)).collect();
            args.extend([m1[&v], qs[n - recs.len() + known.len()]]);
            let mut e = o.apps(hyps[&v], &args);
            if moves {
                let (i, y, total, z) = (nest(o, idx), o.var(v), self.total(o, *fam), o.new_var("e", 0));
                let to = o.tuple(&[i, y]);
                let (from, own) = (subst(o, to, m0), o.new_var("own", 0));
                // the left end stays
                let hole = o.var(own);
                m.insert(own, from);
                zs.push((e, z, o.call("Id", &self.tau, &[total, hole, to])));
                e = o.var(z);
            }
            known.push(e);
        }
        let (mut at, mut steps) = (m.clone(), vec![]);
        for v in &k.vs { at.insert(*v, m0[v]); }
        for (i, &(v, fam, idx)) in recs.iter().enumerate() {
            let (to, mut e0, is) = (at[&v], known[i], idx.iter().map(|&a| subst(o, a, m0)).collect::<Vec<A>>());
            if !is.is_empty() { let l = nest(o, &is); e0 = self.fiber(o, fam, "same_refit", l, m0[&v], to, e0) }
            let (u, e) = (o.new_var("u", 0), o.new_var("_", 0));
            let ux = o.var(u);
            at.insert(v, ux);
            let g = goal(o, &at);
            steps.push((o.apps(self.heads[fam], &is), m0[&v], o.lams(&[u, e], g), to, e0));
            at.insert(v, m0[&v]);
        }
        let mut r = o.raw("c Id.refl", &[]);
        for &(a, from, motive, to, e) in steps.iter().rev() { r = o.call("J", &format!("{}, {}", self.tau, self.tau), &[a, from, motive, r, to, e]) }
        if k.all.n > 0 {
            let (w, e) = (o.new_var("w", 0), o.new_var("_", 0));
            let wx = o.var(w);
            for (v, y) in k.vs.iter().zip(parts(o, wx, k.all.n)) { m.insert(*v, y); }
            let mut g = goal(o, &m);
            for &(_, z, ty) in zs.iter().rev() { let ty = subst(o, ty, &m); g = o.mk(AN::Pi(Mode::Explicit, z, ty, g)) }
            let (motive, base) = (o.lams(&[w, e], g), o.lams(&zs.iter().map(|z| z.1).collect::<Vec<_>>(), r));
            let (from, to, ls) = (self.tuple(o, k, m0), self.tuple(o, k, m1), format!("{}, {}", k.all.lev, self.tau));
            let e = o.call("leaf_inj", "", &[qs[0]]);
            r = o.call("J", &ls, &[k.all.ty, from, motive, base, to, e]);
            for z in &zs { r = o.app(r, z.0) }
        }
        lets.iter().rev().fold(r, |r, &(w, e)| o.mk(AN::Let(w, blank, e, r)))
    }
}
fn law_level(tr: &mut Tr, x: E) -> (L, String) {
    let (s, p, z) = (tr.cx.tag(x) - 2, tr.cx.local_type(x), tr.cx.lzero());
    (tr.form_sort(s, p).unwrap_or_else(|| tr.cx.lsucc(z)), tr.form_lev(s, p))
}
fn by_paths(o: &mut Out, tau: &str, t: A, xs: [A; 2]) -> A { let f = o.global("by_paths", tau); let f = o.named(f, Mode::Implicit, "α", t); o.apps(f, &xs) }
fn copies(o: &mut Out, vs: &[V]) -> (Vec<V>, Vec<A>, Map<V, A>) {
    let ws: Vec<V> = vs.iter().map(|&v| { let h = o.text(o.vars[v as usize].hint).to_string(); o.new_var(&h, 0) }).collect();
    let xs: Vec<A> = ws.iter().map(|&w| o.var(w)).collect();
    let m = vs.iter().copied().zip(xs.iter().copied()).collect();
    (ws, xs, m)
}

/// The readable code of a record: an exact term whose inj computes; the short text goes to rterms.
fn short_code(tr: &mut Tr, b: &Block, cs: &Codes, fs: &[FieldA], labels: &[String], name: &str) -> A {
    let (refl, blank, any) = (tr.l.o.raw("c Id.refl", &[]), tr.l.o.blank(), tr.l.o.global("_", ""));
    if fs.iter().all(|f| matches!(f, FieldA::Law(..))) {
        let o = &mut tr.l.o;
        let (f, h) = (o.global("by_law", &cs.tau), o.lams(&[blank, blank], refl));
        let f = o.named(f, Mode::Implicit, "P", cs.heads[0]);
        let r = o.app(f, h);
        tr.l.rterms.insert(name.into(), r);
        return r;
    }
    let ts: Vec<Ty> = fs.iter().zip(&b.cons[0].fields).map(|(f, &x)| match f {
        FieldA::Data(t) => t.clone(),
        &FieldA::Law(v, ty, sort, ref lev) => {
            let p = tr.cx.local_type(x);
            let (h, xs) = tr.cx.spine(p);
            let code = if tr.cx.tag(x) == proof_tag(EL) { Some(tr.code(p)) } else if let (Const(c, ls), Shape::Rec) = (tr.cx.n(h), tr.shape(tr.cx.tag(x) - 2)) { crate::rec::instance(tr, c, ls, &xs, "coded") } else { None };
            let code = code.unwrap_or_else(|| { let o = &mut tr.l.o; let (f, h) = (o.global("by_law", lev), o.lams(&[blank, blank], refl)); let f = o.named(f, Mode::Implicit, "P", ty); o.app(f, h) });
            Ty { v, ty, code, lev: lev.clone(), sort }
        }
        FieldA::Rec { .. } => unreachable!(),
    }).collect();
    let all = sigma(tr, &ts);
    let ((s, sx), (t, tx)) = (new_var(tr, "s"), new_var(tr, "t"));
    let xs: Vec<A> = labels.iter().map(|l| tr.l.o.proj(sx, l)).collect();
    let (to, ys) = (nest(&mut tr.l.o, &xs), parts(&mut tr.l.o, tx, ts.len()));
    let from = record(tr, labels, &ys);
    let o = &mut tr.l.o;
    let shape = (1..ts.len()).fold(any, |r, _| o.mk(AN::Sigma(blank, any, r)));
    let [exact, short] = [all.ty, shape].map(|ty| {
        let f = o.global("by_fields", &format!("{}, {}", all.lev, cs.tau));
        let f = o.named(f, Mode::Implicit, "R", cs.heads[0]);
        let xs = [ty, o.lam(s, to), o.lam(t, from), o.lam(blank, refl)];
        let f = o.apps(f, &xs);
        o.named(f, Mode::Inst, "c", all.code)
    });
    let mut short = short;
    if !has_trees(tr, b.fams[0].c) {
        let mut named = vec!["codes".to_string()];
        let codes: Vec<A> = fs.iter().filter_map(|f| if let FieldA::Data(t) = f { Some(t.code) } else { None }).collect();
        crate::rec::code_names(tr, &codes, &mut named, 4);
        let o = &mut tr.l.o;
        let xs: Vec<A> = named.iter().map(|n| o.global(n, "")).collect();
        let h = o.raw(&if xs.len() == 1 { "c hlevel $g".into() } else { format!("c hlevel ({})", vec!["$g"; xs.len()].join(", ")) }, &xs);
        short = if all.lev == cs.tau { h } else { let AN::Named(f, m, c, _) = o.n(short) else { unreachable!() }; o.mk(AN::Named(f, m, c, h)) };
    }
    tr.l.rterms.insert(name.into(), short);
    exact
}

// Types

/// The impredicative reading of the family j at idx.
fn encoding(tr: &mut Tr, b: &Block, j: usize, idx: &[E]) -> E {
    let mut r = tr.cx.apps(b.fams[j].x, idx);
    for k in b.cons.iter().rev() { r = tr.cx.mk(Pi(k.ty, r)) }
    let xs: Vec<E> = b.fams.iter().map(|f| f.x).collect();
    let r = tr.cx.bind(Pi, &xs, r);
    if let Some(&p) = env().ids.get("P") { tr.cx.binder.insert(r, (p, Bi::Explicit)); }
    r
}
/// The library's family at the explicit arguments; a relation goes in as its proofs.
fn family(tr: &mut Tr, name: &str, xs: &[E], s: &Sig) -> A {
    let top = xs.len() as u32 + 1;
    let ys: Vec<A> = xs.iter().zip(&s.params).filter(|x| x.1.mode == Mode::Explicit).map(|(&x, _)| {
        let t = tr.cx.local_type(x);
        let (zs, r) = open_tagged(tr, t, usize::MAX, top, &mut |_, _, _| DATA);
        if !matches!(tr.cx.n(r), Sort(_)) { return tr.var(x, false) }
        let e = tr.cx.apps(x, &zs);
        let (e, vs) = (tr.ty(e), vars(tr, &zs));
        tr.l.o.lams(&vs, e)
    }).collect();
    tr.l.o.call(name, "", &ys)
}
fn con_type(tr: &mut Tr, b: &Block, k: &Con) -> A {
    let r = tr.cx.apps(b.fams[k.fam].x, &k.idx);
    let r = tr.ty(r);
    pis(tr, &k.fields, r)
}
/// The family of a predicate, at the parameters; bare: inside its declaration.
fn family_head(tr: &mut Tr, b: &Block, j: usize, bare: bool) -> A {
    let c = b.fams[j].c;
    let (u, s) = tr.use_sig(c, b.ls);
    let n = tr.name(u.item, "data");
    let (g, t) = (tr.l.o.global(&n, if bare { "" } else { &u.alevels }), tr.cx.const_type(c, b.ls));
    tr.telescope(g, t, &s, &s.takes, &b.ps, false).0
}
/// The indices of the predicate x at idx, as terms.
fn index_values(tr: &mut Tr, x: E, idx: &[E]) -> Vec<A> {
    let e = tr.cx.apps(x, idx);
    let (mut a, mut r) = (tr.val(e), vec![]);
    while let AN::App(f, y) = tr.l.o.n(a) { r.push(y); a = f }
    r.reverse();
    r
}
fn family_level(tr: &mut Tr, b: &Block) -> String {
    let z = tr.cx.lzero();
    let mut l = tr.cx.lsucc(z);
    let fields = b.cons.iter().flat_map(|k| k.fields.iter().zip(&k.recs).filter(|x| x.1.is_none()).map(|x| *x.0));
    for x in b.fams.iter().flat_map(|f| f.idx.iter().copied()).chain(fields).collect::<Vec<E>>() {
        let k = if tr.cx.tag(x) > 1 { law_level(tr, x).0 } else { let t = tr.cx.local_type(x); data_sort(tr, t) };
        l = tr.cx.lmk(LN::Max(l, k));
    }
    level::alevel(&tr.cx, l)
}
/// The type of a constructor of a predicate's family.
fn family_con(tr: &mut Tr, b: &Block, k: &Con, heads: &[A]) -> A {
    let is = index_values(tr, b.fams[k.fam].x, &k.idx);
    let mut r = tr.l.o.apps(heads[k.fam], &is);
    for (&x, f) in k.fields.iter().zip(&k.recs).rev() {
        let t = match f { Some(f) => { let is = index_values(tr, b.fams[f.fam].x, &f.idx); tr.l.o.apps(heads[f.fam], &is) } None => tr.local_ty(x, false) };
        let v = tr.v(x, false);
        r = tr.l.o.mk(AN::Pi(Mode::Explicit, v, t, r));
    }
    r
}
fn implicit(o: &mut Out, f: &str, levels: &str, xs: &[(&str, A)]) -> A { let f = o.global(f, levels); xs.iter().fold(f, |f, x| o.named(f, Mode::Implicit, x.0, x.1)) }
fn raw_con(tr: &mut Tr, b: &Block, k: &Con) -> A { let i = item_at(tr, k.c, b.ls); let n = crate::base::item_name(i, "con"); tr.l.o.global(&n, "") }
fn type_takes(tr: &mut Tr, item: ItemId, s: &mut Sig) {
    let (c, ls) = tr.own(item);
    let np = ind(c).params;
    plain_indices(s, np, usize::MAX, true);
    let t = tr.cx.const_type(c, ls);
    let (xs, _) = tr.open_sig(t, s);
    let b = open_block(tr, c, ls, &xs[..np], xs.len() as u32 + 1);
    if b.class == Class::Data && b.fams.iter().any(|f| env().binders(decl(f.c).ty).len() < np + f.idx.len()) { fail!("ind", "hidden indices") }
    let mut terms: Vec<A> = b.ps.iter().map(|&x| tr.local_ty(x, false)).collect();
    for f in &b.fams { for &y in &f.idx { terms.push(tr.local_ty(y, false)) } }
    if b.class == Class::Pred && as_data(c) {
        let heads: Vec<A> = b.fams.iter().map(|f| tr.var(f.x, false)).collect();
        for k in &b.cons { terms.push(family_con(tr, &b, k, &heads)) }
        if light(c) { s.form = false }
    } else if b.class == Class::Pred { let e = encoding(tr, &b, 0, &b.fams[0].idx); terms.push(tr.val(e)) }
    else { for k in &b.cons { for &x in &k.fields { terms.push(tr.local_ty(x, false)) } if b.class == Class::Data { terms.push(con_type(tr, &b, k)) } } }
    let main = tr.codes_in(&b.ps, &terms);
    s.takes[..np].copy_from_slice(&main);
    if matches!(b.class, Class::Record | Class::Data) {
        for k in &b.cons {
            for f in fields_of(tr, &b, k) { match f { FieldA::Data(t) => terms.push(t.code), FieldA::Rec { ys, .. } => terms.extend(ys.iter().map(|y| y.code)), _ => {} } }
        }
        for f in &b.fams { let u = bundle(tr, &f.idx); if u.n > 0 { terms.push(u.code) } }
    }
    let all = tr.codes_in(&b.ps, &terms);
    s.coded_takes[..np].copy_from_slice(&all);
}
fn type_slots(tr: &mut Tr, item: ItemId) -> Vec<Slot> {
    let (c, ls) = tr.own(item);
    let d = ind(c);
    if d.all[0] != c { let i = item_at(tr, d.all[0], ls); tr.name(i, "main"); return vec![] }
    let items: Vec<ItemId> = d.all.iter().map(|&t| item_at(tr, t, ls)).collect();
    let sigs: Vec<_> = items.iter().map(|&i| tr.sig(i)).collect();
    let opened: Vec<(Vec<E>, E)> = d.all.iter().zip(&sigs).map(|(&t, s)| { let t = tr.cx.const_type(t, ls); tr.open_sig(t, s) }).collect();
    let base = opened.iter().map(|x| x.0.len()).max().unwrap() as u32 + 1;
    let b = open_block(tr, c, ls, &opened[0].0[..d.params], base);
    let name = |i: ItemId, p: &str| crate::base::item_name(i, p);
    let levels = level::level_params(item).join(", ");
    let mut r = vec![];
    // the head of a part at the parameters
    let at = |tr: &mut Tr, j: usize, part: &str, levels: &str, coded: bool| -> (Vec<Binder>, A) {
        let s = &sigs[j];
        let bs = tr.binders(&b.ps, s, if coded { &s.coded_takes } else { &s.takes }, coded);
        let f = tr.l.o.global(&name(items[j], part), levels);
        let f = tr.at_vars(f, &bs);
        (bs, f)
    };
    if matches!(b.class, Class::PropRecord | Class::Pred) {
        let data = as_data(c).then(|| family_level(tr, &b));
        if let Some(l) = &data {
            let bare: Vec<A> = (0..items.len()).map(|j| at(tr, j, "data", "", false).1).collect();
            for j in 0..items.len() {
                let (bs, u) = (at(tr, j, "data", "", false).0, tr.l.o.univ(l));
                let (params, result) = (bs.len(), pis(tr, &b.fams[j].idx, u));
                let ctors = b.cons.iter().filter(|k| k.fam == j).map(|k| (name(item_at(tr, k.c, ls), "con"), family_con(tr, &b, k, &bare))).collect();
                r.push(Slot { mutual: (items.len() > 1) as u32, ..slot(items[j], name(items[j], "data"), "data", bs, result, Body::Data { params, ctors }) });
            }
        }
        for j in 0..items.len() {
            let (s, (xs, res), it) = (&sigs[j], &opened[j], items[j]);
            let part = if s.res == Res::Pred { "code" } else { "main" };
            let bs = tr.binders(xs, s, &s.takes, false);
            let all = |tr: &mut Tr, p: &str| { let f = tr.l.o.global(&name(it, p), &levels); tr.at_vars(f, &bs) };
            let lev = { let f = tr.cx.mk(Const(d.all[j], ls)); tr.record_sort(f).map_or("0".to_string(), |l| level::alevel(&tr.cx, l)) };
            let (code, form, zero, result) = (all(tr, part), all(tr, "form"), tr.l.o.univ(&lev), tr.ty(*res));
            let el = tr.l.o.call("El", "", &[code]);
            let arrow = |tr: &mut Tr, a, z| { let v = tr.l.o.blank(); tr.l.o.mk(AN::Pi(Mode::Explicit, v, a, z)) };
            let (h, hx) = new_var(tr, "h");
            let (enc, dec, line);
            if b.class == Class::PropRecord {
                let fs = b.cons[0].fields.iter().enumerate().map(|(i, &x)| (label(it, i), tr.v(x, false), tr.local_ty(x, false))).collect();
                r.push(slot(it, name(it, "form"), "data", bs.clone(), zero, Body::Record(fs)));
                let body = tr.l.o.call("⟪◌⟫", &lev, &[form]);
                r.push(Slot { abbrev: true, ..slot(it, name(it, part), "def", bs.clone(), result, Body::Term(body)) });
                let (y, i) = (tr.l.o.new_var("y", 0), tr.l.o.new_var("i", 0));
                let same = tr.l.o.lams(&[h, y, i], hx);
                (enc, dec, line) = (tr.l.o.call("Prf-intro", &lev, &[form]), tr.l.o.call("Prf-elim", &lev, &[form, same]), vec![]);
            } else {
                let f = &b.fams[j];
                let n = xs.len() - d.params;
                let e = encoding(tr, &b, j, &f.idx);
                let e = tr.cx.bind(Lam, &f.idx, e);
                let e = tr.cx.beta(e, &xs[d.params..]);
                let m = tr.cx.mark();
                let body = if let Some(l) = &data {
                    let u = tr.cx.infer(e);
                    if !tr.cx.defeq(u, *res) { fail!("ind", "the indices of {}", show(f.c)) }
                    let (ys, _) = open_tagged(tr, u, usize::MAX, b.top, &mut |tr, _, a| tr.first_tag(a));
                    let (g, is) = (at(tr, j, "data", &levels, false).1, [&xs[d.params..], &ys[..]].concat().iter().map(|&y| tr.var(y, false)).collect::<Vec<A>>());
                    let (g, vs) = (tr.l.o.apps(g, &is), vars(tr, &ys));
                    let g = tr.l.o.call("⟪◌⟫", l, &[g]);
                    tr.l.o.lams(&vs, g)
                } else if let Some(w) = crate::base::twin(it) { let f = family(tr, &w.labels[0], xs, s); tr.l.o.call("⟪◌⟫", "", &[f]) } else if n == f.idx.len() { tr.val(e) } else { tr.data_arg(e, *res) };
                let t = tr.cx.take(m);
                let needs = tr.items_of(t);
                r.push(Slot { unfolding: tr.line(&needs), ..slot(it, name(it, part), "def", bs.clone(), result, Body::Term(body)) });
                if s.res != Res::Pred { continue }
                if let (true, Some(l)) = (by_family(c), &data) {
                    let all: Vec<Binder> = bs.iter().map(|b| Binder { mode: if b.mode == Mode::Explicit { Mode::Implicit } else { b.mode }, ..b.clone() }).collect();
                    let (g, is) = (at(tr, j, "data", &levels, false).1, xs[d.params..].iter().map(|&y| tr.var(y, false)).collect::<Vec<A>>());
                    let g = tr.l.o.apps(g, &is);
                    let (t, f) = (arrow(tr, g, el), implicit(&mut tr.l.o, "prf", l, &[("P", g)]));
                    let shut = Slot { unfolding: vec![name(it, part)], ..slot(it, name(it, "close"), "opaque", all.clone(), t, Body::Term(f)) };
                    let free = |s: &str| { let mut s = s.to_string(); while all.iter().any(|b| b.name == s) || level::level_params(it).contains(&s) || crate::names::levels(it).iter().any(|l| l.1 == s) { s.push('\'') } s };
                    let (k, (goal, gx), m) = (free("κ"), new_var(tr, "C"), tr.l.o.new_var("m", 0));
                    let (u, mere, step) = (tr.l.o.univ(&k), tr.l.o.call("Mere", &k, &[gx]), arrow(tr, g, gx));
                    let t = arrow(tr, step, gx);
                    let (t, mx) = (arrow(tr, el, t), tr.l.o.var(m));
                    let f = implicit(&mut tr.l.o, "Prf-open", &format!("{l}, {k}"), &[("P", g), ("C", gx)]);
                    let f = tr.l.o.named(f, Mode::Inst, "m", mx);
                    let more = [Binder { mode: Mode::Implicit, name: "Goal".into(), var: goal, ty: u }, Binder { mode: Mode::Inst, name: "mGoal".into(), var: m, ty: mere }];
                    let mut open = Slot { name: name(it, "open"), binders: [&all[..], &more].concat(), result: t, body: Body::Term(f), ..shut.clone() };
                    open.levels.push(k);
                    r.extend([shut, open]);
                }
                if !s.form { r.push(Slot { abbrev: true, ..slot(it, name(it, "form"), "def", bs.clone(), zero, Body::Term(el)) }); continue }
                let v = tr.l.o.new_var("out", 0);
                r.push(slot(it, name(it, "form"), "data", bs.clone(), zero, Body::Record(vec![("out".into(), v, el)])));
                let (x, y) = (tr.l.o.proj(hx, "out"), record(tr, &["out".into()], &[hx]));
                (enc, dec, line) = (tr.l.o.lam(h, x), tr.l.o.lam(h, y), vec![]);
            }
            if d.structure_like() {
                let (a, z) = (arrow(tr, form, el), arrow(tr, el, form));
                r.push(Slot { unfolding: line.clone(), ..slot(it, name(it, "enc"), "opaque", bs.clone(), a, Body::Term(enc)) });
                r.push(Slot { unfolding: line, ..slot(it, name(it, "dec"), "opaque", bs.clone(), z, Body::Term(dec)) });
            }
            r.extend(crate::rec::form_slots(tr, it, &bs, b.class != Class::PropRecord, &lev));
        }
        if b.class == Class::Pred && data.is_none() {
            for j in 0..items.len() {
                let part = if sigs[j].res == Res::Pred { "code" } else { "main" };
                for (k, p) in ["fold", "unfold"].into_iter().enumerate() {
                    let (t, s, e, se) = fold_type(tr, &b, j, k == 0);
                    let (result, bs) = (tr.form_ty(s, t), at(tr, j, p, &levels, false).0);
                    if let Some(w) = crate::base::twin(items[j]) {
                        let ps: Vec<A> = bs.iter().filter(|x| x.mode == Mode::Explicit).map(|x| tr.l.o.var(x.var)).collect();
                        let body = tr.l.o.call(&format!("{}_{p}", w.labels[1]), "", &ps);
                        let line = w.line.iter().map(|x| named(x)).chain([items[j]]).collect::<Vec<_>>();
                        r.push(Slot { unfolding: tr.line(&line), ..slot(items[j], name(items[j], p), "opaque", bs, result, Body::Term(body)) });
                        continue;
                    }
                    let h = tr.cx.local(b.top, e, proof_tag(if k == 0 { se } else { EL }));
                    let (hx, vs) = (tr.var(h, false), vars(tr, &[&b.fams[j].idx[..], &[h]].concat()));
                    let body = if k == 0 { tr.to_el(hx, se, e) } else { tr.from_el(hx, se, e) };
                    let body = tr.l.o.lams(&vs, body);
                    let plain = b.cons.iter().all(|k| k.fields.is_empty());
                    let x = attempt(|| if !plain { None } else if k == 0 { tr.enc_term(hx, se, e) } else { tr.dec_term(hx, se, e) }).ok().flatten().filter(|&x| crate::rec::bound(tr, x, &bs));
                    let x = x.or_else(|| tr.with_dec(&name(items[j], p), &[], |t| { t.l.dec.bare = true; let r = attempt(|| if k == 0 { t.to_el(hx, se, e) } else { t.from_el(hx, se, e) }); t.l.dec.bare = false; r.ok() }).filter(|&x| crate::rec::bound(tr, x, &bs)));
                    if let Some(x) = x { let x = tr.l.o.lams(&vs, x); tr.l.rterms.insert(name(items[j], p), x); }
                    r.push(Slot { unfolding: vec![name(items[j], part)], ..slot(items[j], name(items[j], p), "opaque", bs, result, Body::Term(body)) });
                }
            }
        }
        return r;
    }
    let (tau, above) = (level::alevel(&tr.cx, b.fams[0].sort), level::value(&tr.cx, b.fams[0].sort));
    let univ = tr.l.o.univ(&tau);
    let heads: Vec<A> = (0..items.len()).map(|j| at(tr, j, "main", &levels, false).1).collect();
    let cs = Codes { tau, above, heads, bundles: b.fams.iter().map(|f| bundle(tr, &f.idx)).collect(), i: new_var(tr, "i") };
    let fs: Vec<Vec<FieldA>> = b.cons.iter().map(|k| fields_of(tr, &b, k)).collect();
    let (none, two) = (Map::default(), ["code".to_string(), "inj".to_string()]);
    if b.class == Class::Record {
        let labels = crate::base::labels(item);
        let fields = b.cons[0].fields.iter().zip(&labels).map(|(&x, l)| (l.clone(), tr.v(x, false), tr.local_ty(x, false))).collect();
        let bs = at(tr, 0, "main", "", false).0;
        r.push(slot(item, name(item, "main"), "data", bs, univ, Body::Record(fields)));
        let ((s, sx), (t, tx), (p, px)) = (new_var(tr, "s"), new_var(tr, "t"), new_var(tr, "p"));
        let [m0, m1] = [sx, tx].map(|x| fs[0].iter().zip(&labels).map(|(f, l)| (f.v(), tr.l.o.proj(x, l))).collect::<Map<V, A>>());
        let whole = tr.cx.mk(Const(c, ls));
        let whole = tr.cx.apps(whole, &b.ps);
        if crate::base::view(item) {
            let (x, h) = (b.cons[0].fields[0], b.cons[0].fields[1]);
            let line: Vec<ItemId> = crate::base::made(item).unwrap().line[2..].iter().map(|x| named(x)).collect();
            let (line, p, bs) = (tr.line(&line), tr.cx.local_type(h), tr.binders(&b.ps, &sigs[0], &vec![false; b.ps.len()], true));
            let (law, v, xv, xt) = (tr.ty(p), tr.v(x, false), tr.var(x, false), tr.local_ty(x, false));
            let [stored, store, back] = ["Stored", ".store", ".law"].map(|p| made(tr, whole, p, false, "").unwrap());
            let o = &mut tr.l.o;
            let (to, blank, first) = (o.app(stored, xv), o.blank(), o.proj(sx, &labels[0]));
            let to = o.mk(AN::Pi(Mode::Explicit, blank, law, to));
            let (to, from) = (o.mk(AN::Pi(Mode::Explicit, v, xt, to)), subst(o, law, &[(v, first)].into_iter().collect()));
            let from = o.mk(AN::Pi(Mode::Explicit, s, cs.heads[0], from));
            for (p, t, e) in [("store", to, store), ("law", from, back)] { r.push(Slot { unfolding: line.clone(), ..slot(item, name(item, p), "opaque", bs.clone(), t, Body::Term(e)) }) }
        }
        if let Some(body) = made(tr, whole, "coded", true, "") {
            let (result, bs) = (tr.l.o.call("Coded", &cs.tau, &[cs.heads[0]]), at(tr, 0, "coded", "", true).0);
            r.push(Slot { abbrev: true, ..slot(item, name(item, "coded"), "def", bs, result, Body::Term(body)) });
            return r;
        }
        if labels.first().is_some_and(|l| l == "0") {
            let ts: Vec<Ty> = fs[0].iter().zip(&b.cons[0].fields).map(|(f, &x)| if let FieldA::Data(t) = f { t.clone() } else { coded_ty(tr, x) }).collect();
            let (body, result, bs) = (sigma(tr, &ts).code, tr.l.o.call("Coded", &cs.tau, &[cs.heads[0]]), at(tr, 0, "coded", "", true).0);
            r.push(Slot { abbrev: true, ..slot(item, name(item, "coded"), "def", bs, result, Body::Term(body)) });
            return r;
        }
        let short = short_code(tr, &b, &cs, &fs[0], &labels, &name(item, "coded"));
        if has_trees(tr, c) {
            let (result, bs) = (tr.l.o.call("Coded", &cs.tau, &[cs.heads[0]]), at(tr, 0, "coded", "", true).0);
            r.push(Slot { abbrev: true, ..slot(item, name(item, "coded"), "def", bs, result, Body::Term(short)) });
            return r;
        }
        let code = cs.chain(&mut tr.l.o, &fs[0], &m0, &none);
        let inj = if fs[0].iter().all(|f| matches!(f, FieldA::Law(..))) { tr.l.o.lam(cs.i.0, sx) } else {
            cs.paths(&mut tr.l.o, &fs[0], &m0, &m1, &none, px, |o, mi| {
                let (ls, xs): (Vec<Sym>, Vec<A>) = fs[0].iter().zip(&labels).map(|(f, l)| (o.sym(l), mi[&f.v()])).unzip();
                let (ls, xs) = (o.list(&ls), o.list(&xs));
                o.mk(AN::Record(ls, xs))
            })
        };
        let both = [tr.l.o.lam(s, code), tr.l.o.lams(&[s, t, p], inj)];
        let (body, result, bs) = (by_paths(&mut tr.l.o, &cs.tau, cs.heads[0], both), tr.l.o.call("Coded", &cs.tau, &[cs.heads[0]]), at(tr, 0, "coded", "", true).0);
        r.push(slot(item, name(item, "coded"), "opaque", bs, result, Body::Term(body)));
        return r;
    }
    // the declarations
    let bare: Map<V, A> = (0..items.len()).map(|j| (tr.v(b.fams[j].x, false), at(tr, j, "main", "", false).1)).collect();
    for j in 0..items.len() {
        let bs = tr.binders(&opened[j].0, &sigs[j], &sigs[j].takes, false);
        let params = bs.len() - b.fams[j].idx.len();
        let ctors = b.cons.iter().filter(|k| k.fam == j).map(|k| { let (t, i) = (con_type(tr, &b, k), item_at(tr, k.c, ls)); let t = subst(&mut tr.l.o, t, &bare); (name(i, "con"), crate::rec::braced(tr, i, t)) }).collect();
        r.push(Slot { mutual: (items.len() > 1) as u32, ..slot(items[j], name(items[j], "main"), "data", bs, univ, Body::Data { params, ctors }) });
    }
    // the projections of a recursive structure
    for k in b.cons.iter().filter(|k| ind(b.fams[k.fam].c).fields.is_some()) {
        let (j, con, vs) = (k.fam, raw_con(tr, &b, k), vars(tr, &k.fields));
        let (x, xv) = new_var(tr, "x");
        let mut m: Map<V, A> = (0..items.len()).map(|j| (tr.v(b.fams[j].x, false), cs.heads[j])).collect();
        for (i, &y) in k.fields.iter().enumerate() {
            let (t, (bs, f)) = (tr.local_ty(y, false), at(tr, j, part_of_field(i), &levels, false));
            let o = &mut tr.l.o;
            let (t, y) = (subst(o, t, &m), o.var(vs[i]));
            let (motive, case) = (o.lam(x, t), o.case(con, &"x".repeat(vs.len()), &vs, y));
            let z = o.new_var("z", 0);
            let zv = o.var(z);
            let body = o.elim(zv, &[motive], &[case]);
            let (result, body) = (o.mk(AN::Pi(Mode::Explicit, x, cs.heads[j], t)), o.lam(z, body));
            m.insert(vs[i], o.app(f, xv));
            r.push(Slot { abbrev: true, ..slot(items[j], name(items[j], part_of_field(i)), "def", bs, result, Body::Term(body)) });
        }
    }
    let trees = d.all.iter().all(|&t| has_trees(tr, t));
    data_codes(tr, &b, &cs, &fs, &items, &levels, &at, trees, &mut r);
    for j in 0..items.len() {
        let (s, xs) = (&sigs[j], &opened[j].0);
        let bs = tr.binders(xs, s, &s.coded_takes, true);
        let is: Vec<A> = xs[d.params..].iter().map(|&x| tr.var(x, false)).collect();
        let (vc, vi) = (at(tr, j, "vcode", &levels, true).1, at(tr, j, "vinj", &levels, true).1);
        let o = &mut tr.l.o;
        let (t, code) = (o.apps(cs.heads[j], &is), o.apps(vc, &is));
        let inj = if is.is_empty() { vi } else {
            let vs = ["x", "y", "p"].map(|h| o.new_var(h, 0));
            let [x, y, p] = vs.map(|v| o.var(v));
            let (e, l) = (o.apps(vi, &[&is[..], &[x], &is[..], &[y, p]].concat()), nest(o, &is));
            let e = if trees { cs.fiber(o, j, "same_refit", l, x, y, e) } else { let l = o.lam(cs.i.0, l); cs.refit(o, j, l, x, y, e) };
            o.lams(&vs, e)
        };
        let result = o.call("Coded", &cs.tau, &[t]);
        let body = if trees { record(tr, &two, &[code, inj]) } else { by_paths(o, &cs.tau, t, [code, inj]) };
        r.push(Slot { abbrev: trees, ..slot(items[j], name(items[j], "coded"), if trees { "def" } else { "opaque" }, bs, result, Body::Term(body)) });
    }
    r
}

/// The type of fold or unfold with its shape, and the encoding with its shape.
fn fold_type(tr: &mut Tr, b: &Block, j: usize, fold: bool) -> (E, Sh, E, Sh) {
    let f = &b.fams[j];
    let (e, t) = (encoding(tr, b, j, &f.idx), tr.cx.mk(Const(f.c, b.ls)));
    let t = tr.cx.apps(t, &[&b.ps[..], &f.idx[..]].concat());
    let r = tr.cx.mk(if fold { Pi(e, t) } else { Pi(t, e) });
    let mut se = EL;
    for k in b.cons.iter().rev() { let d = flat_shape(tr, k.ty); se = tr.sh(Shape::Pi(Some(d), se)) }
    for _ in &b.fams { se = tr.sh(Shape::Pi(None, se)) }
    let mut s = tr.sh(if fold { Shape::Pi(Some(se), EL) } else { Shape::Pi(Some(EL), se) });
    for &y in f.idx.iter().rev() { let d = (tr.cx.tag(y) > 1).then_some(EL); s = tr.sh(Shape::Pi(d, s)) }
    (tr.cx.bind(Pi, &f.idx, r), s, e, se)
}
/// The variables and the shape of a case; each recursive field has a new variable for its hypothesis.
fn pattern(o: &mut Out, fs: &[FieldA]) -> (Vec<V>, String, Map<V, A>) {
    let (mut vs, mut shape, mut hyps) = (vec![], String::new(), Map::default());
    for f in fs {
        vs.push(f.v());
        if let FieldA::Rec { v, .. } = f { let h = o.new_var("ih", 0); vs.push(h); shape.push_str("rh"); hyps.insert(*v, o.var(h)); } else { shape.push('x') }
    }
    (vs, shape, hyps)
}
type At<'a> = &'a dyn Fn(&mut Tr, usize, &str, &str, bool) -> (Vec<Binder>, A);
fn con_pattern(s: &str, n: usize) -> String {
    let s = if s.contains('◌') { s.replace('◌', " $ ").split_whitespace().collect::<Vec<_>>().join("\u{2}") } else { format!("{s}{}", "\u{2}$".repeat(n)) };
    if n == 0 { s } else { format!("({s})") }
}
/// The code of a plain data type by clauses: no field is a proof, and none names another.
fn code_clauses(tr: &mut Tr, b: &Block, cs: &Codes, fs: &[Vec<FieldA>], item: ItemId, levels: &str, at: At) -> Option<[Slot; 2]> {
    for f in fs {
        let named = tr.l.o.variables(&f.iter().flat_map(|x| if let FieldA::Data(t) = x { vec![t.ty, t.code] } else { vec![] }).collect::<Vec<A>>());
        if f.len() > 6 || f.iter().any(|x| matches!(x, FieldA::Law(..)) || named.contains(&x.v())) { return None }
    }
    let ((bs, code), inj) = (at(tr, 0, "vcode", levels, true), at(tr, 0, "vinj", levels, true).1);
    let names: Vec<String> = b.cons.iter().map(|k| { let i = item_at(tr, k.c, b.ls); crate::rec::con_name(tr, k.c, i) }).collect::<Option<_>>()?;
    tr.l.used.retain(|u| u.1 != "con");
    let cons: Vec<A> = b.cons.iter().map(|k| raw_con(tr, b, k)).collect();
    let shape = |k: usize| con_pattern(&names[k], fs[k].len());
    let head = (0..bs.len()).fold("\u{1}".to_string(), |s, k| format!("{s} @{k}"));
    let (o, tau, many) = (&mut tr.l.o, &cs.tau, fs.len() > 1);
    let at_field = |o: &mut Out, f: &str, t: &Ty| { let f = implicit(o, f, &format!("{}, {tau}", t.lev), &[("A", t.ty)]); o.named(f, Mode::Inst, "c", t.code) };
    let (mut codes, mut injs) = (vec![], vec![]);
    for (k, f) in fs.iter().enumerate() {
        let vs: Vec<V> = f.iter().map(|x| x.v()).collect();
        let xs: Vec<A> = f.iter().map(|x| { let (v, g) = (o.var(x.v()), if let FieldA::Data(t) = x { at_field(o, "leaf", t) } else { code }); o.app(g, v) }).collect();
        let mut t = match xs.split_last() { None => o.global("ind_nil", tau), Some((&l, r)) => r.iter().rev().fold(l, |t, &x| o.call("ind_pair", tau, &[x, t])) };
        if many { let n = o.nat(crate::big::Big::of(k as u32)); t = o.call("ind_tag", tau, &[n, t]) }
        let g = o.global(&format!("{head} {}", shape(k)), "");
        codes.push(o.case(g, &"x".repeat(vs.len()), &vs, t));
        let ws: Vec<V> = vs.iter().map(|&v| { let h = format!("{}'", o.text(o.vars[v as usize].hint)); o.new_var(&h, 0) }).collect();
        let p = o.new_var("p", 0);
        let mut q = o.var(p);
        if many { q = o.call("untag", "", &[q]) }
        let mut es = vec![cons[k]];
        for (i, x) in f.iter().enumerate() {
            let here = if i + 1 == f.len() { q } else { o.call("first_of", "", &[q]) };
            q = o.call("rest_of", "", &[q]);
            es.push(if let FieldA::Data(_) = x { o.call("leaf_inj", "", &[here]) } else { let (x, y) = (o.var(vs[i]), o.var(ws[i])); o.apps(inj, &[x, y, here]) });
        }
        let t = if f.is_empty() { o.raw("c Id.refl", &[]) } else { o.call(&format!("Id-cong{}", ["", "₂", "₃", "₄", "₅", "₆"][f.len() - 1]), "", &es) };
        let (g, all) = (o.global(&format!("{head} {0} {0} $", shape(k)), ""), [&vs[..], &ws[..], &[p]].concat());
        injs.push(o.case(g, &"x".repeat(all.len()), &all, t));
    }
    if many {
        let (p, tt, g) = (o.new_var("p", 0), o.global("tt", ""), o.global(&format!("{head} _ _ $"), ""));
        let px = o.var(p);
        let t = o.call("tags_apart", "", &[px, tt]);
        injs.push(o.case(g, "x", &[p], t));
    }
    let (g, cons): (A, Vec<A>) = (o.global(crate::clauses::CLAUSES, ""), names.iter().map(|c| o.global(&format!("\u{3}{c}"), "")).collect());
    let (x, y, blank, u) = (o.new_var("x", 0), o.new_var("y", 0), o.blank(), o.global("V⁰", tau));
    let (xv, yv) = (o.var(x), o.var(y));
    let claim = cs.goal(o, 0, code, true, (&[], xv), (&[], yv));
    let claim = [y, x].iter().fold(claim, |t, &v| o.mk(AN::Pi(Mode::Explicit, v, cs.heads[0], t)));
    let types = [o.mk(AN::Pi(Mode::Explicit, blank, cs.heads[0], u)), claim];
    let bodies = [o.elim(g, &cons, &codes), o.elim(g, &cons, &injs)];
    Some([0, 1].map(|k| Slot { abbrev: true, ..slot(item, crate::base::item_name(item, ["vcode", "vinj"][k]), "def", bs.clone(), types[k], Body::Term(bodies[k])) }))
}
fn data_codes(tr: &mut Tr, b: &Block, cs: &Codes, fs: &[Vec<FieldA>], items: &[ItemId], levels: &str, at: At, trees: bool, r: &mut Vec<Slot>) {
    let m = items.len();
    if trees && m == 1 && b.fams[0].idx.is_empty() && !fs.is_empty() { if let Some(two) = code_clauses(tr, b, cs, fs, items[0], levels, at) { r.extend(two); return } }
    let ks: Vec<Kept> = if trees { fs.iter().map(|f| kept(tr, f)).collect() } else { vec![] };
    let cons: Vec<A> = b.cons.iter().map(|k| raw_con(tr, b, k)).collect();
    let ends: Vec<Vec<A>> = b.cons.iter().map(|k| index_terms(tr, b.fams[k.fam].x, &k.idx)).collect();
    let idx: Vec<Vec<(V, A)>> = b.fams.iter().map(|f| f.idx.iter().map(|&y| (tr.v(y, false), tr.local_ty(y, false))).collect()).collect();
    let vcodes: Vec<A> = (0..m).map(|j| at(tr, j, "vcode", levels, true).1).collect();
    let names: Vec<String> = items.iter().map(|&i| crate::base::item_name(i, "vcode")).collect();
    let binders: Vec<Vec<Binder>> = (0..m).map(|j| at(tr, j, "vcode", levels, true).0).collect();
    let vinj = at(tr, 0, "vinj", levels, true).1;
    let written: Option<Vec<String>> = if trees && m == 1 && !fs.is_empty() { b.cons.iter().map(|k| { let i = item_at(tr, k.c, b.ls); crate::rec::con_name(tr, k.c, i) }).collect() } else { None };
    tr.l.used.retain(|u| u.1 != "con");
    let o = &mut tr.l.o;
    let none = Map::default();
    let universe = o.global("V⁰", &cs.tau);
    // by clauses: the head, each constructor's pattern behind blanks for the indices, and calls for the hypotheses
    let (head, blanks) = ((0..binders[0].len()).fold("\u{1}".to_string(), |s, k| format!("{s} @{k}")), " _".repeat(idx[0].len()));
    let calls = |o: &mut Out, f: A, k: usize| -> Map<V, A> { fs[k].iter().filter_map(|x| if let FieldA::Rec { v, idx, .. } = x { let (g, y) = (o.apps(f, idx), o.var(*v)); Some((*v, o.app(g, y))) } else { None }).collect() };
    let clauses = |o: &mut Out, cases: &[A]| { let (g, cons): (A, Vec<A>) = (o.global(crate::clauses::CLAUSES, ""), written.iter().flatten().map(|c| o.global(&format!("\u{3}{c}"), "")).collect()); o.elim(g, &cons, cases) };
    // (is) (x : T is) → body, over new variables
    let over = |o: &mut Out, j: usize, pi: bool, body: &mut dyn FnMut(&mut Out, &[A], A) -> A| {
        let (ws, is, map) = copies(o, &idx[j].iter().map(|y| y.0).collect::<Vec<_>>());
        let x = o.new_var("x", 0);
        let xv = o.var(x);
        let mut t = body(o, &is, xv);
        if !pi { return o.lams(&[&ws[..], &[x]].concat(), t) }
        let u = o.apps(cs.heads[j], &is);
        t = o.mk(AN::Pi(Mode::Explicit, x, u, t));
        for k in (0..ws.len()).rev() { let u = subst(o, idx[j][k].1, &map); t = o.mk(AN::Pi(Mode::Explicit, ws[k], u, t)) }
        t
    };
    let number = |k: usize| b.cons[..k].iter().filter(|c| c.fam == b.cons[k].fam).count();
    let alone = |j: usize| b.cons.iter().filter(|c| c.fam == j).count() == 1;
    let motives: Vec<A> = (0..m).map(|j| over(o, j, false, &mut |_, _, _| universe)).collect();
    let cases: Vec<A> = (0..cons.len()).map(|k| {
        let (vs, shape, mut hyps) = pattern(o, &fs[k]);
        if written.is_some() { hyps = calls(o, vcodes[0], k) }
        let own: Map<V, A> = fs[k].iter().map(|f| (f.v(), o.var(f.v()))).collect();
        let mut t = if trees { cs.tree_chain(o, &fs[k], &ks[k], &own, &hyps) } else { cs.chain(o, &fs[k], &none, &hyps) };
        if !alone(b.cons[k].fam) { let n = o.nat(crate::big::Big::of(number(k) as u32)); t = o.call("ind_tag", &cs.tau, &[n, t]) }
        if let Some(w) = &written {
            let (g, vs) = (o.global(&format!("{head}{blanks} {}", con_pattern(&w[k], fs[k].len())), ""), fs[k].iter().map(|f| f.v()).collect::<Vec<V>>());
            return o.case(g, &"x".repeat(vs.len()), &vs, t);
        }
        o.case(cons[k], &shape, &vs, t)
    }).collect();
    for j in 0..m {
        let (result, body) = (over(o, j, true, &mut |_, _, _| universe), if written.is_some() { clauses(o, &cases) } else { over(o, j, false, &mut |o, _, x| o.elim(x, &motives, &cases)) });
        r.push(Slot { abbrev: trees, ..slot(items[j], names[j].clone(), "def", binders[j].clone(), result, Body::Term(body)) });
    }
    let claim = |o: &mut Out, j: usize, is: &[A], x: A| over(o, j, true, &mut |o, js, y| cs.goal(o, j, vcodes[j], trees, (is, x), (js, y)));
    let motives: Vec<A> = (0..m).map(|j| over(o, j, false, &mut |o, is, x| claim(o, j, is, x))).collect();
    let mut cases: Vec<A> = (0..cons.len()).map(|k| {
        let j = b.cons[k].fam;
        let (vs, shape, mut hyps) = pattern(o, &fs[k]);
        if written.is_some() { hyps = calls(o, vinj, k) }
        let own: Vec<V> = fs[k].iter().map(|f| f.v()).collect();
        let xs: Vec<A> = own.iter().map(|&v| o.var(v)).collect();
        let x = o.apps(cons[k], &xs);
        let motive = over(o, j, false, &mut |o, js, y| cs.goal(o, j, vcodes[j], trees, (&ends[k], x), (js, y)));
        let ((ws, _, m1), p) = (copies(o, &own), o.new_var("p", 0));
        let px = o.var(p);
        let any = o.global("_", "");
        let q = if alone(j) { px } else if written.is_some() { o.call("untag", "", &[px]) } else if trees { o.call("same_untag", &cs.tau, &[any, any, any, px]) } else { o.call("ind_untag", &cs.tau, &[px]) };
        let (space, point) = if ends[k].is_empty() { (cs.heads[j], x) } else { let i = nest(o, &ends[k]); (cs.total(o, j), o.tuple(&[i, x])) };
        let end = |o: &mut Out, mi: &Map<V, A>| subst(o, point, mi);
        let m0: Map<V, A> = own.iter().copied().zip(xs.iter().copied()).collect();
        let from = |o: &mut Out, q: A| if trees { cs.same(o, &fs[k], &ks[k], (space, point, point), &m0, &m1, &hyps, q) } else { cs.paths(o, &fs[k], &none, &m1, &hyps, q, end) };
        let same = if fs[k].iter().filter(|f| !matches!(f, FieldA::Law(..))).count() < 2 || alone(j) { from(o, q) } else {
            let w = o.new_var("p", 0);
            let wx = o.var(w);
            let t = from(o, wx);
            o.mk(AN::Let(w, any, q, t))
        };
        if let Some(w) = &written {
            let (g, all) = (o.global(&format!("{head}{blanks} {0}{blanks} {0} $", con_pattern(&w[k], own.len())), ""), [&own[..], &ws[..], &[p]].concat());
            return o.case(g, &"x".repeat(all.len()), &all, same);
        }
        let same = o.lam(p, same);
        let mut inner = vec![o.case(cons[k], &"x".repeat(ws.len()), &ws, same)];
        if !alone(j) {
            let tt = o.global("tt", "");
            let t = if trees { o.call("same_apart", "", &[any, any, any, any, any, px, tt]) } else { o.call("ind_apart", "", &[px, tt]) };
            let t = o.lam(p, t);
            inner.push(o.case(any, "", &[], t));
        }
        let t = over(o, j, false, &mut |o, _, y| o.elim(y, &[motive], &inner));
        o.case(cons[k], &shape, &vs, t)
    }).collect();
    if written.is_some() && !alone(0) {
        let (p, tt, g) = (o.new_var("p", 0), o.global("tt", ""), o.global(&format!("{head}{blanks} _{blanks} _ $"), ""));
        let px = o.var(p);
        let t = o.call("tags_apart", "", &[px, tt]);
        cases.push(o.case(g, "x", &[p], t));
    }
    for j in 0..m {
        let (result, body) = (over(o, j, true, &mut |o, is, x| claim(o, j, is, x)), if written.is_some() { clauses(o, &cases) } else { over(o, j, false, &mut |o, _, x| o.elim(x, &motives, &cases)) });
        let s = slot(items[j], crate::base::item_name(items[j], "vinj"), if trees { "def" } else { "opaque" }, binders[j].clone(), result, Body::Term(body));
        r.push(if trees { Slot { abbrev: true, ..s } } else { Slot { unfolding: names.clone(), ..s } });
    }
}

// Constructors and recursors

/// Locals for fold and unfold of each family, from the level b.top on.
fn folds(tr: &mut Tr, b: &Block) -> Vec<[E; 2]> {
    (0..b.fams.len()).map(|j| [true, false].map(|fold| {
        let (t, s, ..) = fold_type(tr, b, j, fold);
        tr.cx.local(b.top + 2 * j as u32 + fold as u32, t, proof_tag(s))
    })).collect()
}
/// a with the constants for the locals of folds.
fn close_folds(tr: &mut Tr, b: &Block, fs: &[[E; 2]], a: A) -> A {
    let (mut m, free) = (Map::default(), tr.l.o.variables(&[a]));
    for (j, f) in fs.iter().enumerate() {
        for (x, part) in [(f[0], "fold"), (f[1], "unfold")] {
            let v = tr.v(x, false);
            if !free.contains(&v) { continue }
            let (u, s) = tr.use_sig(b.fams[j].c, b.ls);
            let (g, t) = (tr.global(&u, part), tr.cx.const_type(b.fams[j].c, b.ls));
            m.insert(v, tr.telescope(g, t, &s, &s.takes, &b.ps, false).0);
        }
    }
    subst(&mut tr.l.o, a, &m)
}
fn finish(tr: &mut Tr, e: E, r: E, res: Res) -> A {
    let Res::Proof(s) = res else { return tr.data_arg(e, r) };
    let was = std::mem::replace(&mut tr.l.in_proof, true);
    let t = tr.check(e, r, s);
    tr.l.in_proof = was;
    t
}
fn con_body(tr: &mut Tr, c: Name, ls: Ls, xs: &[E], r: E, res: Res) -> A {
    let Kind::Ctor { ind: t, params, .. } = decl(c).kind else { unreachable!() };
    let b = open_block(tr, t, ls, &xs[..params], xs.len() as u32 + 1);
    let k = b.cons.iter().position(|k| k.c == c).unwrap();
    let (con, fields) = (&b.cons[k], &xs[params..]);
    if b.class != Class::Pred {
        let vs: Vec<A> = fields.iter().map(|&x| tr.var(x, false)).collect();
        if b.class == Class::Data { let f = raw_con(tr, &b, con); return tr.l.o.apps(f, &vs) }
        if let (true, Some(f)) = (crate::base::view(t), made(tr, r, "store", false, "")) {
            let h = tr.proof_arg(fields[1], tr.cx.local_type(fields[1]), EL);
            let h = tr.l.o.apps(f, &[vs[0], h]);
            return viewed(tr, t, vs[0], h);
        }
        if let Some(f) = made(tr, r, "mk", true, "") {
            let vs: Vec<A> = fields.iter().zip(vs).map(|(&x, v)| if tr.cx.tag(x) > 1 { tr.proof_arg(x, tr.cx.local_type(x), EL) } else { v }).collect();
            return tr.l.o.apps(f, &vs);
        }
        let i = item_at(tr, t, ls);
        let e = record(tr, &crate::base::labels(i), &vs);
        let Res::Proof(s) = res else { return e };
        let rec = tr.sh(Shape::Rec);
        if s == rec { return e }
        let u = tr.form_ty(rec, r);
        let e = tr.l.o.mk(AN::Ann(u, e));
        return tr.coerce(e, rec, r, s, r);
    }
    if as_data(t) {
        let (l, heads) = (family_level(tr, &b), (0..b.fams.len()).map(|j| family_head(tr, &b, j, false)).collect::<Vec<A>>());
        let was = std::mem::replace(&mut tr.l.in_proof, true);
        let (mut args, mut steps) = (vec![], vec![]);
        let family = |tr: &mut Tr, j: usize, idx: &[E]| {
            let idx: Vec<E> = idx.iter().map(|&i| tr.cx.subst(i, &con.fields, fields)).collect();
            let (is, c) = (index_values(tr, b.fams[j].x, &idx), tr.cx.mk(Const(b.fams[j].c, b.ls)));
            (tr.l.o.apps(heads[j], &is), tr.cx.apps(c, &[&b.ps[..], &idx[..]].concat()))
        };
        for (i, &x) in fields.iter().enumerate() {
            let own = con.fields[i];
            args.push(if let Some(f) = &con.recs[i] {
                let ((p, t), hint) = (family(tr, f.fam, &f.idx), { let v = tr.v(x, false); tr.l.o.text(tr.l.o.vars[v as usize].hint).to_string() });
                let (h, (d, dx)) = (tr.check(x, t, EL), new_var(tr, &format!("{hint}'")));
                steps.push((p, h, d));
                dx
            } else if tr.cx.tag(own) > 1 { tr.check(x, tr.cx.local_type(x), tr.cx.tag(own) - 2) } else { tr.val(x) });
        }
        let ((q, _), f, both) = (family(tr, con.fam, &con.idx), raw_con(tr, &b, con), format!("{l}, {l}"));
        let (short, o) = (tr.l.dec.on, &mut tr.l.o);
        let mut e = o.apps(f, &args);
        if steps.is_empty() { let f = if short { o.global("prf", "") } else { implicit(o, "prf", &l, &[("P", q)]) }; e = o.app(f, e) }
        for (i, &(p, h, d)) in steps.iter().enumerate().rev() {
            let (last, dx) = (i + 1 == steps.len(), o.var(d));
            let g = match o.n(e) { AN::App(g, x) if short && last && x == dx => g, _ => o.lam(d, e) };
            let by = if last { "Prf-map" } else { "Prf-bind" };
            let f = if short { o.global(by, "") } else { implicit(o, by, &both, &[("P", p), ("Q", q)]) };
            e = o.apps(f, &[g, h]);
        }
        let Res::Proof(s) = res else { unreachable!() };
        let e = tr.from_el(e, s, r);
        tr.l.in_proof = was;
        return e;
    }
    let fs = folds(tr, &b);
    let mut bound: Vec<E> = b.fams.iter().map(|f| f.x).collect();
    let top = b.top + 2 * fs.len() as u32;
    for (i, k) in b.cons.iter().enumerate() { bound.push(tr.cx.local(top + i as u32, k.ty, DATA)) }
    let args: Vec<E> = con.fields.iter().zip(&con.recs).map(|(&x, r)| match r {
        None => x,
        Some(r) => {
            let h = tr.cx.apps(x, &r.ys);
            let e = tr.cx.apps(fs[r.fam][1], &[&r.idx[..], &[h], &bound[..]].concat());
            tr.cx.bind(Lam, &r.ys, e)
        }
    }).collect();
    let e = tr.cx.apps(bound[b.fams.len() + k], &args);
    let e = tr.cx.subst(e, &con.fields, fields);
    let e = tr.cx.bind(Lam, &bound, e);
    let idx: Vec<E> = con.idx.iter().map(|&i| tr.cx.subst(i, &con.fields, fields)).collect();
    let e = tr.cx.apps(fs[con.fam][0], &[&idx[..], &[e]].concat());
    let a = finish(tr, e, r, res);
    close_folds(tr, &b, &fs, a)
}

/// Opens the written Π of t with these tags, above the level top.
pub fn open_tagged(tr: &mut Tr, mut t: E, n: usize, mut top: u32, tag: &mut dyn FnMut(&mut Tr, usize, E) -> u32) -> (Vec<E>, E) {
    let mut ys = vec![];
    while let (Pi(a, b), true) = (tr.cx.n(t), ys.len() < n) {
        let g = tag(tr, ys.len(), a);
        let y = local_at(tr, t, top, a, g);
        top = tr.cx.level(y) + 1;
        ys.push(y);
        t = tr.cx.inst(b, &[y]);
    }
    (ys, t)
}
fn rec_body(tr: &mut Tr, c: Name, ls: Ls, xs: &[E], r: E, res: Res) -> A {
    let Kind::Rec(d) = &decl(c).kind else { unreachable!() };
    let own = tr.cx.ls(ls);
    let ls = tr.cx.levels(&own[own.len() - decl(d.all[0]).levels.len()..]);
    let b = open_block(tr, d.all[0], ls, &xs[..d.params], xs.len() as u32 + 1);
    let (motives, minors) = (&xs[d.params..][..d.motives], &xs[d.params + d.motives..][..d.minors]);
    let (idx, major) = (&xs[d.params + d.motives + d.minors..d.major()], xs[d.major()]);
    let j = d.all.iter().position(|&t| t == d.ind).unwrap();
    match b.class {
        Class::Record | Class::PropRecord => {
            let fs: Vec<E> = (0..b.cons[0].fields.len()).map(|i| tr.cx.mk(Proj(d.ind, i as u32, major))).collect();
            let e = tr.cx.apps(minors[0], &fs);
            let w = tr.cx.local_type(major);
            if let (Res::Data, Some(eta)) = (res, made(tr, w, "eta", true, "")) {
                let from = tr.cx.infer(e);
                let (x, line, v, t) = (tr.data_arg(e, from), tr.ty(r), tr.v(major, false), tr.var(major, false));
                let (line, eta) = (tr.l.o.lam(v, line), tr.l.o.app(eta, t));
                return tr.l.o.call("std.Path.subst", "", &[line, eta, x]);
            }
            finish(tr, e, r, res)
        }
        Class::Data => {
            let proof = matches!(res, Res::Proof(_));
            let ms: Vec<A> = motives.iter().map(|&m| {
                let t = tr.cx.local_type(m);
                let (ys, _) = open_tagged(tr, t, usize::MAX, b.top, &mut |tr, _, a| tr.first_tag(a));
                let e = tr.cx.apps(m, &ys);
                let (e, vs) = (tr.ty(e), vars(tr, &ys));
                tr.l.o.lams(&vs, e)
            }).collect();
            let cases: Vec<A> = b.cons.iter().zip(minors).map(|(k, &m)| {
                let (u, s) = tr.use_sig(k.c, ls);
                let (n, t) = (k.fields.len(), tr.cx.local_type(m));
                let all = n + k.recs.iter().flatten().count();
                let (ys, end) = open_tagged(tr, t, all, b.top, &mut |tr, i, a| {
                    if i < n { if let PK::Proof(h) = s.params[d.params + i].kind { proof_tag(h) } else { DATA } } else if proof { proof_tag(flat_shape(tr, a)) } else { DATA }
                });
                let e = tr.cx.apps(m, &ys);
                let body = finish(tr, e, end, if proof { Res::Proof(EL) } else { Res::Data });
                let (mut vs, mut shape, mut h) = (vec![], String::new(), n);
                for i in 0..n {
                    vs.push(tr.v(ys[i], false));
                    if k.recs[i].is_some() { vs.push(tr.v(ys[h], false)); h += 1; shape.push_str("rh") } else { shape.push('x') }
                }
                let f = tr.name(u.item, "con");
                let f = tr.l.o.global(&f, "");
                tr.l.o.case(f, &shape, &vs, body)
            }).collect();
            let x = tr.var(major, false);
            tr.l.o.elim(x, &ms, &cases)
        }
        Class::Pred if as_data(d.ind) => {
            let (l, heads) = (family_level(tr, &b), (0..b.fams.len()).map(|j| family_head(tr, &b, j, false)).collect::<Vec<A>>());
            let was = std::mem::replace(&mut tr.l.in_proof, true);
            // the family at the indices of h : T ps is, a variable d of it, and the proof that stands for h
            let member = |tr: &mut Tr, j: usize, is: &[E], h: E| {
                let (is, v) = (index_values(tr, b.fams[j].x, is), tr.v(h, false));
                let hint = tr.l.o.text(tr.l.o.vars[v as usize].hint).to_string();
                let (p, (d, dx)) = (tr.l.o.apps(heads[j], &is), new_var(tr, &hint));
                let f = implicit(&mut tr.l.o, "prf", &l, &[("P", p)]);
                (p, d, v, tr.l.o.app(f, dx))
            };
            let ms: Vec<A> = motives.iter().enumerate().map(|(j, &m)| {
                let t = tr.cx.local_type(m);
                let (ys, _) = open_tagged(tr, t, usize::MAX, b.top, &mut |tr, _, a| tr.first_tag(a));
                let (e, n) = (tr.cx.apps(m, &ys), ys.len() - 1);
                let (e, mut vs, (_, d, v, h)) = (tr.ty(e), vars(tr, &ys[..n]), member(tr, j, &ys[..n], ys[n]));
                vs.push(d);
                let e = subst(&mut tr.l.o, e, &[(v, h)].into_iter().collect());
                tr.l.o.lams(&vs, e)
            }).collect();
            let cases: Vec<A> = b.cons.iter().zip(minors).map(|(k, &m)| {
                let (n, t) = (k.fields.len(), tr.cx.local_type(m));
                let all = n + k.recs.iter().flatten().count();
                let tags: Vec<u32> = k.fields.iter().map(|&x| tr.cx.tag(x)).collect();
                let (ys, end) = open_tagged(tr, t, all, b.top, &mut |_, i, _| if i < n { tags[i] } else { proof_tag(EL) });
                let e = tr.cx.apps(m, &ys);
                let body = tr.check(e, end, EL);
                let (mut vs, mut shape, mut h, mut by) = (vec![], String::new(), n, Map::default());
                for i in 0..n {
                    let Some(f) = &k.recs[i] else { vs.push(tr.v(ys[i], false)); shape.push('x'); continue };
                    let is: Vec<E> = f.idx.iter().map(|&x| tr.cx.subst(x, &k.fields, &ys[..n])).collect();
                    let (_, d, v, p) = member(tr, f.fam, &is, ys[i]);
                    by.insert(v, p);
                    vs.extend([d, tr.v(ys[h], false)]);
                    h += 1;
                    shape.push_str("rh");
                }
                let (body, u) = (subst(&mut tr.l.o, body, &by), tr.use_sig(k.c, ls).0);
                let f = tr.name(u.item, "con");
                let f = tr.l.o.global(&f, "");
                tr.l.o.case(f, &shape, &vs, body)
            }).collect();
            let ((p, x, ..), q, h) = (member(tr, j, idx, major), tr.val(r), tr.check(major, tr.cx.local_type(major), EL));
            let o = &mut tr.l.o;
            let xv = o.var(x);
            let e = o.elim(xv, &ms, &cases);
            let (e, f) = (o.lam(x, e), implicit(o, "Prf-ind", &l, &[("P", p), ("q", q)]));
            let e = o.apps(f, &[e, h]);
            let Res::Proof(s) = res else { unreachable!() };
            let e = tr.from_el(e, s, r);
            tr.l.in_proof = was;
            e
        }
        Class::Pred => {
            let fs = folds(tr, &b);
            let top = b.top + 2 * fs.len() as u32;
            let e = if matches!(res, Res::Proof(_)) { induction(tr, &b, &fs, top, motives, minors, j, idx, major) } else { large(tr, &b, &fs, top, motives[0], minors, idx, major, r) };
            let a = finish(tr, e, r, res);
            close_folds(tr, &b, &fs, a)
        }
    }
}
/// By the family of T idx ∧ ∀ h, motive idx h.
fn induction(tr: &mut Tr, b: &Block, fs: &[[E; 2]], top: u32, motives: &[E], minors: &[E], j: usize, idx: &[E], major: E) -> E {
    let cx = &mut tr.cx;
    let and = named("And");
    let both = |cx: &mut Cx, j: usize, is: &[E], top: u32| {
        let t = cx.mk(Const(b.fams[j].c, b.ls));
        let t = cx.apps(t, &[&b.ps[..], is].concat());
        let h = cx.local(top, t, DATA);
        let m = cx.apps(motives[j], &[is, &[h]].concat());
        (t, h, cx.bind(Pi, &[h], m))
    };
    let cs: Vec<E> = (0..b.fams.len()).map(|j| { let (t, _, m) = both(cx, j, &b.fams[j].idx, top); let e = cx.call("And", &[], &[t, m]); cx.bind(Lam, &b.fams[j].idx, e) }).collect();
    let xs: Vec<E> = b.fams.iter().map(|f| f.x).collect();
    let steps: Vec<E> = b.cons.iter().zip(minors).map(|(k, &m)| {
        let t = cx.subst(k.ty, &xs, &cs);
        let (ys, _) = cx.open_pis(t, top, k.fields.len());
        let (mut args, mut hyps) = (vec![], vec![]);
        for (i, r) in k.recs.iter().enumerate() {
            let Some(r) = r else { args.push(k.fields[i]); continue };
            let x = cx.apps(k.fields[i], &r.ys);
            let (l, q) = (cx.mk(Proj(and, 0, x)), cx.mk(Proj(and, 1, x)));
            let q = cx.app(q, l);
            args.push(cx.bind(Lam, &r.ys, l));
            hyps.push(cx.bind(Lam, &r.ys, q));
        }
        let (t, h, all) = both(cx, k.fam, &k.idx, top + ys.len() as u32);
        let f = cx.mk(Const(k.c, b.ls));
        let (made, e) = (cx.apps(f, &[&b.ps[..], &args[..]].concat()), cx.apps(m, &[&args[..], &hyps[..]].concat()));
        let e = cx.bind(Lam, &[h], e);
        let e = cx.call("And.intro", &[], &[t, all, made, e]);
        let e = cx.subst(e, &k.fields, &ys);
        cx.bind(Lam, &ys, e)
    }).collect();
    let e = cx.apps(fs[j][1], &[idx, &[major], &cs[..], &steps[..]].concat());
    let e = cx.mk(Proj(and, 1, e));
    cx.app(e, major)
}
/// Into data: by False.rec, or along the equation between the indices.
fn large(tr: &mut Tr, b: &Block, fs: &[[E; 2]], top: u32, motive: E, minors: &[E], idx: &[E], major: E, r: E) -> E {
    let (f, level) = (&b.fams[0], tr.cx.sort_of(r));
    let cx = &mut tr.cx;
    if b.cons.is_empty() {
        let no = cx.call("False", &[], &[]);
        let (c, m) = (cx.bind(Lam, &f.idx, no), cx.mk(Lam(no, r)));
        let e = cx.apps(fs[0][1], &[idx, &[major, c]].concat());
        return cx.call("False.rec", &[level], &[m, e]);
    }
    let k = &b.cons[0];
    if k.recs.iter().any(|r| r.is_some()) { fail!("large", "{}: a recursive predicate, into data", show(f.c)) }
    // each datum among the fields is an index; the proofs come out one by one
    let (data, laws): (Vec<E>, Vec<E>) = k.fields.iter().partition(|&&x| cx.tag(x) == DATA);
    let place: Vec<usize> = data.iter().map(|x| k.idx.iter().position(|i| i == x).unwrap()).collect();
    let (own, given): (Vec<E>, Vec<E>) = place.iter().map(|&i| (f.idx[i], idx[i])).unzip();
    let others: Vec<E> = f.idx.iter().copied().filter(|y| !own.contains(y)).collect();
    if !others.is_empty() && own.iter().any(|&y| mentions(cx, cx.local_type(y), &others)) { fail!("large", "{}: a field whose type moves with an index", show(f.c)) }
    let mut got: Vec<E> = vec![];
    for (i, &h) in laws.iter().enumerate() {
        let t = cx.local_type(h);
        let t = cx.bind(Pi, &laws[..i], t);
        let (again, _) = cx.open_pis(t, top, i);
        let step = cx.bind(Lam, &again, h);
        let (c, step) = (cx.subst(t, &data, &own), cx.bind(Lam, &k.fields, step));
        let c = cx.bind(Lam, &f.idx, c);
        got.push(cx.apps(fs[0][1], &[idx, &[major, c, step], &got[..]].concat()));
    }
    let args: Vec<E> = k.fields.iter().map(|x| match data.iter().position(|y| y == x) { Some(i) => given[i], None => got[laws.iter().position(|y| y == x).unwrap()] }).collect();
    let minor = cx.apps(minors[0], &args);
    if others.is_empty() { return minor }
    if k.idx.iter().any(|&i| !laws.is_empty() && mentions(cx, i, &laws)) { fail!("large", "{}: an index names a proof", show(f.c)) }
    let [start, start_own] = [&given, &own].map(|ys| k.idx.iter().map(|&i| cx.subst(i, &data, ys)).collect::<Vec<E>>());
    // the indices as one type, by PSigma
    let n = f.idx.len();
    let mut steps = vec![];
    let mut ty = cx.local_type(f.idx[n - 1]);
    for k in (0..n - 1).rev() {
        let a = cx.local_type(f.idx[k]);
        let ls = [cx.sort_of(a), cx.sort_of(ty)];
        let fam = cx.bind(Lam, &f.idx[k..k + 1], ty);
        ty = cx.call("PSigma", &ls, &[a, fam]);
        steps.push((ls, a, fam));
    }
    steps.reverse();
    let tuple = |cx: &mut Cx, is: &[E]| {
        let mut t = f.idx[n - 1];
        for k in (0..n - 1).rev() { let (ls, a, fam) = steps[k]; t = cx.call("PSigma.mk", &ls, &[a, fam, f.idx[k], t]) }
        cx.subst(t, &f.idx, is)
    };
    let (l, from, to) = (cx.sort_of(ty), tuple(cx, &start), tuple(cx, idx));
    let (a, z, made) = (tuple(cx, &start_own), tuple(cx, &f.idx), tuple(cx, &k.idx));
    let (c, refl) = (cx.call("Eq", &[l], &[ty, a, z]), cx.call("Eq.refl", &[l], &[ty, made]));
    let (c, refl) = (cx.bind(Lam, &f.idx, c), cx.bind(Lam, &k.fields, refl));
    let e = cx.apps(fs[0][1], &[idx, &[major, c, refl]].concat());
    let w = cx.local(top, ty, DATA);
    let (mut is, mut x) = (vec![], w);
    for k in 0..n { if k + 1 == n { is.push(x) } else { let s = named("PSigma"); is.push(cx.mk(Proj(s, 0, x))); x = cx.mk(Proj(s, 1, x)) } }
    let q = cx.call("Eq", &[l], &[ty, from, w]);
    let q = cx.local(top + 1, q, DATA);
    let head = cx.mk(Const(f.c, b.ls));
    let (t, t0) = (cx.apps(head, &[&b.ps[..], &is[..]].concat()), cx.apps(head, &[&b.ps[..], &start[..]].concat()));
    let h = cx.local(top + 2, t, DATA);
    let m = cx.apps(motive, &[&is[..], &[h]].concat());
    let m = cx.bind(Pi, &[h], m);
    let (m, at) = (cx.bind(Lam, &[w, q], m), cx.mk(Lam(t0, minor)));
    cx.call("Eq.rec", &[level, l], &[ty, from, m, at, to, e, major])
}
/// The binders' locals, the result, the body and the names to unfold.
fn member(tr: &mut Tr, item: ItemId, s: &Sig) -> (Vec<E>, A, A, Vec<String>) {
    let (c, ls) = tr.own(item);
    let t = tr.cx.const_type(c, ls);
    let (xs, r) = tr.open_sig(t, s);
    let res = if let Res::Proof(h) = s.res { Res::Proof(tr.own_shape(h, r)) } else { s.res };
    let result = if let Res::Proof(h) = res { tr.form_ty(h, r) } else { tr.ty(r) };
    let m = tr.cx.mark();
    let body = if let Kind::Ctor { .. } = decl(c).kind { con_body(tr, c, ls, &xs, r, s.res) } else { rec_body(tr, c, ls, &xs, r, res) };
    let mut line = vec![];
    if let Res::Proof(_) = s.res { let t = tr.cx.take(m); let needs = tr.items_of(t); line = tr.line(&needs) }
    let (t, extra) = match &decl(c).kind { Kind::Ctor { ind, .. } => (*ind, 0), Kind::Rec(d) => (d.ind, decl(c).levels.len() - decl(d.ind).levels.len()), _ => unreachable!() };
    if as_data(t) && extra == 0 {
        for &f in &ind(t).all { let (u, s) = tr.use_sig(f, ls); line.push(tr.name(u.item, if s.res == Res::Pred { "code" } else { "main" })) }
    }
    (xs, result, body, line)
}
/// Sets s.takes, s.coded_takes (and s.form) for a type, a constructor or a recursor.
pub fn takes(tr: &mut Tr, item: ItemId, s: &mut Sig) {
    let was = tr.open.take();
    let r = attempt(|| {
        let c = level::item_const(item).0;
        match &decl(c).kind {
            Kind::Ind(_) => return type_takes(tr, item, s),
            Kind::Rec(d) if !matches!(s.res, Res::Proof(_)) => for i in d.major() - d.indices..d.major() { if let PK::Type { .. } = s.params[i].kind { plain_indices(s, i, i + 1, false) } },
            _ => {}
        }
        let (xs, result, body, _) = member(tr, item, s);
        let mut terms: Vec<A> = xs.iter().map(|&x| tr.local_ty(x, false)).collect();
        terms.extend([result, body]);
        s.takes = tr.codes_in(&xs, &terms);
    });
    tr.open = was;
    if let Err(f) = r { std::panic::panic_any(f) }
}
/// The slots of a type (its block at the first member; parts main, coded or code, form, enc, dec), of a constructor's wrapper, or of a recursor.
pub fn slots(tr: &mut Tr, item: ItemId) -> Vec<Slot> {
    if let Kind::Ind(_) = decl(level::item_const(item).0).kind { return type_slots(tr, item) }
    let s = tr.sig(item);
    if crate::rec::constructor(item, &s) { member(tr, item, &s); return vec![] }
    let (xs, result, body, unfolding) = member(tr, item, &s);
    let (bs, proof) = (tr.binders(&xs, &s, &s.takes, false), matches!(s.res, Res::Proof(_)));
    let name = tr.name(item, "main");
    if proof && tr.open.is_some() { if let Some(x) = tr.with_dec(&name, &unfolding, |t| { t.l.in_proof = false; Some(member(t, item, &s).2) }).filter(|&x| crate::rec::bound(tr, x, &bs)) { tr.l.rterms.insert(name.clone(), x); } }
    vec![Slot { abbrev: !proof, unfolding, ..slot(item, name, if proof { "opaque" } else { "def" }, bs.clone(), result, Body::Term(body)) }]
}
