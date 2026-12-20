// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant whose propositional arguments may be plain statements: a use of a generic item at Prop, or a lemma of logic with a twin in Base.Plain.
use crate::dec_elim::*;
use crate::env::*;
use crate::level;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use std::rc::Rc;

/// Lean's names, the twin, the parameters with a Mere (* the only one, named m), and a flag: i, all are implicit; P, the name of the only one.
pub const TWINS: &[(&str, &str, &str, &str)] = &[
    ("Iff.refl Iff.rfl", "↔_refl", "", "i"),
    ("Iff.symm", "↔_symm", "", ""),
    ("Iff.trans", "↔_trans", "", ""),
    ("and_self_iff", "×_self", "", ""),
    ("Or.imp", "∨_imp", "", ""),
    ("or_congr Iff.or", "∨_congr", "", ""),
    ("Not.imp_symm", "¬_imp_symm", "a", ""),
    ("not_imp_comm Decidable.not_imp_comm", "¬_imp_comm", "a b", ""),
    ("Exists.imp", "∃_imp", "", ""),
    ("exists_congr", "∃_congr", "", ""),
    ("forall_congr'", "Π_congr", "", ""),
    ("Classical.byContradiction by_contradiction by_contra Decidable.byContradiction Decidable.of_not_not of_not_not Classical.by_contradiction Decidable.by_contra", "suppose_not", "*", "P"),
    ("Classical.em Decidable.em em", "∨_em", "*", "P"),
    ("iff_true_intro", "↔_true", "", ""),
    ("iff_false_intro", "↔_false", "", ""),
    ("or_iff_left_of_imp", "∨_iff_left_of_imp", "a", ""),
    ("or_self_iff", "∨_self", "a", ""),
    ("Quot.ind", "quot_ind", "β", ""),
    ("Quot.inductionOn", "quot_induction_on", "motive", ""),
];
type B = Box<Tm>;
/// A shape with holes for the parameters.
pub enum Tm { Fix(Sh), Hole(usize, Vec<E>), Pi(Option<B>, E, B), Two(u8, B, B), Not(B), Ex(E, B) }
pub struct Plan { /** written as a family of propositions */ props: Vec<bool>, arity: Vec<Option<usize>>, params: Vec<Option<Tm>>, res: Tm }

fn spoil(t: &Tr, e: E, ys: &[E], ok: &mut [Option<usize>]) { for (k, &y) in ys.iter().enumerate() { if ok[k].is_some() && mentions(t, e, &[y]) { ok[k] = None } } }
fn template(t: &mut Tr, s: Sh, a: E, ys: &[E], ok: &mut [Option<usize>]) -> Tm {
    let sh = t.shape(s);
    let a = if matches!(sh, Shape::El | Shape::Rec) { a } else { t.view(a) };
    let (f, xs) = t.cx.spine(a);
    let local = |t: &mut Tr, d: E| { let l = t.cx.above(&[a]).max(ys.len() as u32 + 1); t.cx.local(l, d, 0) };
    match sh {
        Shape::El => if let Some(k) = ys.iter().position(|&y| y == f).filter(|&k| ok[k] == Some(xs.len())) { for &x in &xs { spoil(t, x, ys, ok) } return Tm::Hole(k, xs) },
        Shape::Pi(d, c) => {
            let Pi(u, b) = t.cx.n(a) else { unreachable!() };
            let d = match d { Some(d) => Some(Box::new(template(t, d, u, ys, ok))), None => { spoil(t, u, ys, ok); None } };
            let x = local(t, u);
            if d.is_some() && t.cx.loose(b) > 0 { let r = t.cx.inst(b, &[x]); if mentions(t, r, &[x]) { spoil(t, u, ys, ok) } }
            let b = t.cx.inst(b, &[x]);
            return Tm::Pi(d, x, Box::new(template(t, c, b, ys, ok)));
        }
        Shape::And(l, r) | Shape::Iff(l, r) | Shape::Or(l, r) => {
            let k = match sh { Shape::And(..) => 0, Shape::Iff(..) => 1, _ => 2 };
            return Tm::Two(k, Box::new(template(t, l, xs[0], ys, ok)), Box::new(template(t, r, xs[1], ys, ok)));
        }
        Shape::Not(l) => return Tm::Not(Box::new(template(t, l, xs[0], ys, ok))),
        Shape::Ex(b) => {
            spoil(t, xs[0], ys, ok);
            let x = local(t, xs[0]);
            let q = t.cx.beta(xs[1], &[x]);
            return Tm::Ex(x, Box::new(template(t, b, q, ys, ok)));
        }
        _ => {}
    }
    spoil(t, a, ys, ok);
    Tm::Fix(s)
}
fn plan(t: &mut Tr, c: Name, ls: Ls, twin: bool) -> Option<Rc<Plan>> {
    if let Some(p) = t.l.dec.elim.plans().get(&(c, ls, twin)) { return p.clone() }
    let (_, sig) = t.use_sig(c, ls);
    let ty = t.cx.const_type(c, ls);
    let n = if twin { env().binders(decl(c).ty).len() } else { sig.params.len() };
    let (ys, r) = t.cx.open_pis(ty, 1, n);
    let tys: Vec<E> = ys.iter().map(|&y| t.cx.local_type(y)).collect();
    let written = { let own = level::own_levels(&mut t.cx, c); let own = t.cx.levels(&own); let g = t.cx.const_type(c, own); t.cx.open_pis(g, 1, n).0 };
    let mut ok: Vec<Option<usize>> = (0..n).map(|i| match t.family(tys[i]) {
        Some((k, l)) if t.cx.is_zero(l) && (if twin { t.family(t.cx.local_type(written[i])).is_some_and(|f| t.cx.is_zero(f.1)) } else { sig.params[i].plain || matches!(sig.params[i].kind, PK::Type { el: true, .. }) && !sig.takes[i] }) => Some(k as usize),
        _ => None,
    }).collect();
    let p = loop {
        let before = ok.clone();
        let mut params = vec![];
        for i in 0..n {
            let s = if twin { t.cx.is_prop(tys[i]).then(|| t.shape_of(tys[i], Style::Native, false)) } else if let PK::Proof(s) = sig.params[i].kind { Some(s) } else { None };
            let dropped = twin && env().binders(decl(c).ty)[i].1 == Bi::Inst && s.is_none();
            params.push(match s { Some(s) => Some(template(t, s, tys[i], &ys, &mut ok)), None => { if !dropped { spoil(t, tys[i], &ys, &mut ok) } None } });
        }
        let s = if twin { t.shape_of(r, Style::Native, false) } else if let Res::Proof(s) = sig.res { s } else { break None };
        let res = template(t, s, r, &ys, &mut ok);
        if ok.iter().all(|k| k.is_none()) { break None }
        if ok == before { break Some(Rc::new(Plan { props: written.iter().map(|&x| t.family(t.cx.local_type(x)).is_some_and(|f| t.cx.is_zero(f.1))).collect(), arity: ok, params, res })) }
    };
    t.l.dec.elim.plans().insert((c, ls, twin), p.clone());
    p
}
type Vals = Vec<Option<(E, Sh)>>;
fn fit(t: &mut Tr, m: &Tm, p: E, s: Sh, bound: &mut Vec<(E, E)>, vals: &mut Vals, xs: &[E]) {
    if let Tm::Hole(k, args) = m {
        if vals[*k].is_some() { return }
        let Some(zs) = args.iter().map(|a| bound.iter().find(|b| b.0 == *a).map(|b| b.1)).collect::<Option<Vec<E>>>() else { return };
        if zs.windows(2).any(|w| t.cx.level(w[0]) >= t.cx.level(w[1])) || zs.iter().any(|&z| t.cx.tag(z) > proof_tag(EL)) { return }
        let v = lams(t, &zs, p);
        let others: Vec<E> = bound.iter().map(|b| b.1).collect();
        if !mentions(t, v, &others) && t.soft(v, xs[*k]) { vals[*k] = Some((v, s)) }
        return;
    }
    if s == EL { return }
    let (u, q) = t.not_as_pi(s, p);
    let q = if t.shape(u) == Shape::Rec { q } else { t.view(q) };
    let ys = t.cx.spine(q).1;
    match (m, t.shape(u)) {
        (Tm::Not(a), Shape::Pi(Some(d), _)) => { let Pi(x, _) = t.cx.n(q) else { return }; fit(t, a, x, d, bound, vals, xs) }
        (Tm::Pi(d, x, c), Shape::Pi(d2, c2)) => {
            let Pi(a, b) = t.cx.n(q) else { return };
            if let (Some(d), Some(d2)) = (d, d2) { fit(t, d, a, d2, bound, vals, xs) }
            let es: Vec<E> = bound.iter().map(|b| b.1).chain(xs.iter().copied()).chain([q]).collect();
            let y = t.fresh(q, a, d2.map_or(DATA, proof_tag), &es);
            let b = t.cx.inst(b, &[y]);
            bound.push((*x, y));
            fit(t, c, b, c2, bound, vals, xs);
            bound.pop();
        }
        (Tm::Two(0, a, b), Shape::And(l, r)) | (Tm::Two(1, a, b), Shape::Iff(l, r)) | (Tm::Two(2, a, b), Shape::Or(l, r)) => { fit(t, a, ys[0], l, bound, vals, xs); fit(t, b, ys[1], r, bound, vals, xs) }
        (Tm::Ex(x, b), Shape::Ex(c)) => {
            let es: Vec<E> = bound.iter().map(|b| b.1).chain(xs.iter().copied()).chain([q]).collect();
            let tag = t.first_tag(ys[0]);
            let y = t.fresh(ys[1], ys[0], tag, &es);
            let r = t.cx.beta(ys[1], &[y]);
            bound.push((*x, y));
            fit(t, b, r, c, bound, vals, xs);
            bound.pop();
        }
        _ => {}
    }
}
fn fill(t: &mut Tr, m: &Tm, vals: &Vals) -> Sh {
    let s = match m {
        Tm::Fix(s) => return *s,
        Tm::Hole(k, _) => return vals[*k].map_or(EL, |v| v.1),
        Tm::Pi(d, _, c) => { let d = d.as_ref().map(|d| fill(t, d, vals)); Shape::Pi(d, fill(t, c, vals)) }
        Tm::Two(k, a, b) => { let (a, b) = (fill(t, a, vals), fill(t, b, vals)); match k { 0 => Shape::And(a, b), 1 => Shape::Iff(a, b), _ => Shape::Or(a, b) } }
        Tm::Not(a) => Shape::Not(fill(t, a, vals)),
        Tm::Ex(_, b) => Shape::Ex(fill(t, b, vals)),
    };
    t.sh(s)
}
/// Its type is told by its head.
fn neutral(t: &mut Tr, e: E) -> bool {
    match t.cx.n(t.cx.head(e)) {
        Local(..) | Proj(..) => true,
        Const(c, ls) => {
            if !matches!(rule(c), None | Some(R::Twin(_) | R::Mk | R::Plain)) { return false }
            if decl(c).proj.is_some() { return true }
            let mut r = t.cx.const_type(c, ls);
            while let Pi(_, b) = t.cx.n(r) { r = b }
            !matches!(t.cx.n(t.cx.head(r)), Var(_))
        }
        _ => false,
    }
}
pub fn poly(t: &mut Tr, e: E, c: Name, ls: Ls, xs: &[E], r: Option<R>, goal: Option<(E, Sh)>) -> Option<(A, Sh, E)> {
    let twin = if let Some(R::Twin(i)) = r { Some(&TWINS[i]) } else { None };
    if decl(c).proj.is_some() { return None }
    let (u, sig) = t.use_sig(c, ls);
    if twin.is_none() && !u.uniform && level::plain(c).is_empty() { return None }
    if u.pattern != 0 && twin.is_some_and(|w| w.1.starts_with("quot")) { return None }
    let plan = plan(t, c, ls, twin.is_some())?;
    let n = plan.params.len();
    let bs = env().binders(decl(c).ty);
    let k = xs.len().min(n);
    if (k..n).any(|i| bs[i].1 != Bi::Explicit || plan.arity[i].is_some() || twin.is_none() && matches!(sig.params[i].kind, PK::Type { .. })) { return None }
    let key = t.site(e, "poly")?;
    let mut vals: Vals = vec![None; n];
    let ty = t.cx.const_type(c, ls);
    if let (Some((mut p, mut s)), true) = (goal, xs.len() <= n) {
        // the goal behind the arguments that are not given
        let (mut ok, mut bound) = (true, vec![]);
        for i in k..n {
            let (u, q) = t.not_as_pi(s, p);
            let (Shape::Pi(d, c2), Pi(a, b)) = (t.shape(u), t.cx.n(q)) else { ok = false; break };
            if let (Some(m), Some(d)) = (&plan.params[i], d) { fit(t, m, a, d, &mut bound, &mut vals, xs) }
            if t.cx.loose(b) > 0 { ok = false; break }
            (p, s) = (b, c2);
        }
        if ok { fit(t, &plan.res, p, s, &mut bound, &mut vals, xs) }
    }
    let mut told = vec![None; k];
    for i in 0..k {
        let Some(m) = &plan.params[i] else { continue };
        if matches!(m, Tm::Fix(_)) || (0..n).all(|j| plan.arity[j].is_none() || vals[j].is_some()) || !neutral(t, xs[i]) { continue }
        let (a, s, p) = t.infer(xs[i]);
        told[i] = Some((a, s, p));
        fit(t, m, p, s, &mut vec![], &mut vals, xs);
    }
    let mut args = xs[..k].to_vec();
    let (mut fams, mut meres, mut r, mut lv) = (vec![NONE; k], vec![NONE; k], ty, t.cx.ls(ls));
    let raw = { let own = level::own_levels(&mut t.cx, u.item); let own = t.cx.levels(&own); t.cx.const_type(c, own) };
    let (mut g2, mut set, mut own) = (raw, vec![None; lv.len()], vec![String::from("0"); n]);
    for i in 0..k {
        let (Pi(d, b), Pi(d2, b2)) = (t.cx.n(r), t.cx.n(g2)) else { return None };
        (r, g2) = (b, b2);
        let Some(ar) = plan.arity[i] else { continue };
        let dom = t.cx.inst(d, &args[..i]);
        let v = vals[i].map_or(xs[i], |v| v.0);
        let (ys, body) = open_family(t, v, dom, ar, &[e]);
        let s = match vals[i] { Some(v) => v.1, None => {
            let s = t.shape_of(body, Style::Native, false);
            match (goal, &plan.res) { (Some((_, s2)), Tm::Hole(j, _)) if *j == i && xs.len() == n && s2 != EL && suits(t, s2, s) => s2, _ => s }
        } };
        args[i] = if ar > 0 && !matches!(t.cx.n(v), Lam(..)) && s != EL { lams(t, &ys, body) } else { v };
        vals[i] = Some((args[i], s));
        let (f, vs) = (t.form_ty(s, body), ys.iter().map(|&y| t.v(y, false)).collect::<Vec<_>>());
        fams[i] = t.l.o.lams(&vs, f);
        if let Some(w) = twin { if w.2 == "*" || w.2.split(' ').any(|m| m == show(bs[i].0)) { let m = mere(t, s, body)?; meres[i] = t.l.o.lams(&vs, m) } } else if sig.params[i].plain {
            if sig.takes[i] { let m = mere(t, s, body)?; meres[i] = t.l.o.lams(&vs, m) }
            own[i] = t.form_lev(s, body);
        } else {
            let LN::Succ(l) = t.cx.ln(t.family(d2)?.1) else { return None };
            let LN::Param(name) = t.cx.ln(l) else { return None };
            let j = decl(c).levels.iter().position(|&x| x == name)?;
            let l = form_sort(t, s, body);
            if let Some(old) = set[j] { if !t.cx.level_eq(old, l) { return None } }
            set[j] = Some(l);
        }
    }
    if twin.is_none() && vals.iter().flatten().all(|v| v.1 == EL) { return None }
    let mut f = match twin { Some(w) => g(t, w.1), None => {
        let z = t.cx.lzero();
        let one = t.cx.lsucc(z);
        for j in 0..lv.len() {
            let Some(l) = set[j] else { continue };
            // a parameter at the same level that stays El
            if !t.cx.level_eq(l, one) && shared(t, raw, decl(c).levels[j], &plan) { return None }
            lv[j] = l
        }
        let l2 = t.cx.levels(&lv);
        let mut u2 = level::resolve(&mut t.cx, c, l2);
        if u2.item != u.item { return None }
        let mut ls: Vec<&str> = u2.alevels.split(", ").collect();
        let from = ls.len() - level::plain(c).len();
        for (j, p) in level::plain(c).iter().enumerate() { ls[from + j] = &own[p.0] }
        u2.alevels = ls.join(", ");
        t.global(&u2, "main")
    } };
    let last = plan.arity.iter().rposition(|a| a.is_some()).unwrap();
    r = ty;
    for i in 0..k {
        let Pi(d, b) = t.cx.n(r) else { unreachable!() };
        r = b;
        let (dom, a) = (t.cx.inst(d, &args[..i]), args[i]);
        let kind = if twin.is_none() { sig.params[i].kind } else { match t.family(dom) { Some((arity, _)) if !plan.props[i] => PK::Type { arity, el: false }, _ => PK::Data } };
        if twin.is_none() || bs[i].1 != Bi::Inst || plan.params[i].is_some() {
            let x = if fams[i] != NONE { fams[i] } else if let Some(m) = &plan.params[i] {
                let s = fill(t, m, &vals);
                match told[i] { Some((x, s1, p1)) => t.coerce(x, s1, p1, s, dom), None => t.check(a, dom, s) }
            } else if let PK::Type { arity, .. } = kind { let (u, x) = (t.cx.infer(a), t.family_arg(a, dom, arity, Want::Ty)); t.conv(x, u, dom, false) } else { t.data_arg(a, dom) };
            f = match twin {
                Some(w) => t.l.o.named(f, if bs[i].1 == Bi::Explicit && w.3 != "i" { Mode::Explicit } else if bs[i].1 == Bi::Inst { Mode::Inst } else { Mode::Implicit }, if w.3 == "P" { "P" } else { show(bs[i].0) }, x),
                None => t.l.o.named(f, sig.params[i].mode, &sig.params[i].name, x),
            };
            if let (None, PK::Type { arity, .. }, true) = (twin, kind, twin.is_none() && sig.takes[i]) { let c = if meres[i] != NONE { meres[i] } else if sig.params[i].plain { t.mere_arg(a, dom, arity) } else { t.family_arg(a, dom, arity, Want::Code) }; f = t.l.o.named(f, sig.params[i].code_mode, &sig.params[i].code, c) }
        }
        if let (Some(w), true) = (twin, i == last) { for j in 0..=i { if meres[j] != NONE { f = t.l.o.named(f, Mode::Inst, &if w.2 == "*" { "m".into() } else { format!("m{}", show(bs[j].0)) }, meres[j]) } } }
    }
    let p = t.cx.inst(r, &args);
    let mut s = fill(t, &plan.res, &vals);
    for i in (k..n).rev() { let d = plan.params[i].as_ref().map(|m| fill(t, m, &vals)); s = t.sh(Shape::Pi(d, s)) }
    let (f, s, p) = t.apply_proof(f, s, p, &xs[k..]);
    Some((t.mark(key, f), s, p))
}
/// A parameter that is no hole stands in the universe u.
fn shared(t: &mut Tr, mut ty: E, u: Name, plan: &Plan) -> bool {
    for a in &plan.arity {
        let Pi(d, b) = t.cx.n(ty) else { return false };
        ty = b;
        if let (None, Some((_, l))) = (a, t.family(d)) { if matches!(t.cx.ln(l), LN::Succ(l) if t.cx.ln(l) == LN::Param(u)) { return true } }
    }
    false
}
/// See level::plain.
pub fn statements(cx: &mut Cx, c: Name) -> Vec<(usize, Name)> {
    fn spoil(cx: &Cx, e: E, st: &mut [u8]) {
        let (mut todo, mut seen) = (vec![e], crate::util::Set::default());
        while let Some(e) = todo.pop() {
            if cx.level(e) == 0 || !seen.insert(e) { continue }
            if let Local(l, ..) = cx.n(e) { if let Some(s) = st.get_mut(l as usize - 1) { *s = 0 } } else { cx.n(e).map(|x, _| { todo.push(x); x }); }
        }
    }
    fn arity(cx: &Cx, mut t: E) -> Option<usize> { let mut n = 0; while let Pi(_, b) = cx.n(t) { t = b; n += 1 } matches!(cx.n(t), Sort(l) if cx.ln(l) == LN::Zero).then_some(n) }
    fn go(cx: &mut Cx, e: E, st: &mut [u8]) {
        let under = |cx: &mut Cx, a: E, b: E, n: usize| { let l = cx.above(&[e]).max(n as u32 + 1); let x = cx.local(l, a, 0); cx.inst(b, &[x]) };
        if let Pi(a, b) = cx.n(e) {
            let r = under(cx, a, b, st.len());
            if cx.is_prop(a) && cx.loose(b) == 0 { go(cx, a, st) } else { spoil(cx, a, st) }
            return go(cx, r, st);
        }
        let (f, xs) = cx.spine(e);
        let mut hole = |cx: &Cx, f: E, n: usize| match cx.n(f) { Local(l, t, _) if l as usize <= st.len() && arity(cx, t) == Some(n) => { let s = &mut st[l as usize - 1]; if *s > 0 { *s = 2 } true } _ => false };
        if hole(cx, f, xs.len()) { return xs.iter().for_each(|&x| spoil(cx, x, st)) }
        match (cx.head_const(f).map_or("", show), xs.len()) {
            ("And" | "Or" | "Iff", 2) | ("Not", 1) => for x in xs { go(cx, x, st) },
            ("Exists", 2) => { if let Lam(a, b) = cx.n(xs[1]) { let r = under(cx, a, b, st.len()); go(cx, r, st) } else if !hole(cx, xs[1], 1) { spoil(cx, xs[1], st) } spoil(cx, xs[0], st) }
            _ => spoil(cx, e, st),
        }
    }
    let (bs, own) = (env().binders(decl(c).ty), level::own_levels(cx, c));
    let own = cx.levels(&own);
    let t = cx.const_type(c, own);
    let (xs, r) = cx.open_pis(t, 1, bs.len());
    let named = |i: usize| { let n = bs[i].0; show(n).chars().all(|c| c.is_alphanumeric() || "'₀₁₂₃₄₅₆₇₈₉".contains(c)) && !decl(c).levels.contains(&n) && !(0..xs.len()).any(|j| j != i && bs[j].0 == n && arity(cx, cx.local_type(xs[j])).is_some()) };
    let mut st: Vec<u8> = (0..xs.len()).map(|i| (bs[i].1 != Bi::Inst && named(i) && arity(cx, cx.local_type(xs[i])).is_some()) as u8).collect();
    if !st.contains(&1) || !cx.is_prop(t) { return vec![] }
    for (i, &x) in xs.iter().enumerate() { let a = cx.local_type(x); if bs[i].1 != Bi::Inst && cx.is_prop(a) { go(cx, a, &mut st) } else { spoil(cx, a, &mut st) } }
    go(cx, r, &mut st);
    // a proof that stands in a later type is stored
    for (i, &x) in xs.iter().enumerate() {
        let a = cx.local_type(x);
        let mut seen = vec![0; xs.len()];
        seen[i] = 1;
        for &y in &xs[i + 1..] { spoil(cx, cx.local_type(y), &mut seen) }
        spoil(cx, r, &mut seen);
        if seen[i] == 0 && cx.is_prop(a) { spoil(cx, a, &mut st) }
    }
    (0..xs.len()).filter(|&i| st[i] == 2).map(|i| (i, bs[i].0)).collect()
}
/// The predicate a as a family of plain statements, and that they are propositions.
pub fn family(t: &mut Tr, a: E, dom: E, arity: u32) -> Option<(A, A, String)> {
    let (ys, body) = open_family(t, a, dom, arity as usize, &[dom]);
    let s = t.shape_of(body, Style::Native, false);
    let (f, m, vs) = (t.form_ty(s, body), mere(t, s, body)?, ys.iter().map(|&y| t.v(y, false)).collect::<Vec<_>>());
    Some((t.l.o.lams(&vs, f), t.l.o.lams(&vs, m), t.form_lev(s, body)))
}
