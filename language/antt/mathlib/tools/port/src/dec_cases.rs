// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A theorem that takes several arguments apart, or one of an indexed type, as clauses: antt solves the indices and drops what cannot be.
use crate::dec_elim::*;
use crate::env::*;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;

#[derive(Clone)]
enum Pat { Var(E), Solved, Con(Name, Ls, Vec<Pat>), /** the record of a boxed type */ Out(Box<Pat>) }
#[derive(Clone)]
struct Case { vars: Vec<E>, pats: Vec<Pat>, /** what stands for each binder */ args: Vec<E>, e: E, p: E, /** equations of indices that are left */ todo: Vec<(E, E)>,
    /// The hypotheses of an induction, each with the indices and the value that it speaks of
    calls: Vec<(E, Vec<E>)>,
    /// Proofs that are members of the predicate's family
    members: Vec<E> }
impl Pat {
    fn put(&mut self, x: E, y: &Pat) { match self { Pat::Var(v) => if *v == x { *self = y.clone() }, Pat::Con(_, _, ps) => for p in ps { p.put(x, y) }, Pat::Out(p) => p.put(x, y), _ => {} } }
}
/// x := v. What hangs on x is bound anew.
fn solve(t: &mut Tr, c: &mut Case, x: E, v: E, pat: Pat) -> Option<()> {
    let (mut from, mut to) = (vec![x], vec![v]);
    c.vars.retain(|&y| y != x);
    let mut hang = vec![];
    loop { let all = [&[x], &hang[..]].concat(); match c.vars.iter().find(|&&y| !hang.contains(&y) && mentions(t, t.cx.local_type(y), &all)) { Some(&y) => hang.push(y), None => break } }
    if mentions(t, v, &hang) { return None }
    hang.sort_by_key(|&y| t.cx.level(y));
    let sorted = |t: &Tr, from: &[E], to: &[E]| { let mut p: Vec<(E, E)> = from.iter().copied().zip(to.iter().copied()).collect(); p.sort_by_key(|p| t.cx.level(p.0)); p.into_iter().unzip::<E, E, Vec<E>, Vec<E>>() };
    for &y in &hang {
        if t.cx.tag(y) == UNBUNDLED { return None }
        let (f, g) = sorted(t, &from, &to);
        let ty = t.cx.subst(t.cx.local_type(y), &f, &g);
        let l = t.cx.above(&[&c.vars[..], &to, &[c.e, c.p]].concat());
        let old = t.v(y, false);
        let n = (l..).map(|l| t.cx.local(l, ty, t.cx.tag(y))).find(|&n| *t.l.vars.entry((n, false)).or_insert(old) == old).unwrap();
        from.push(y); to.push(n);
        c.vars.retain(|&z| z != y);
        c.vars.push(n);
        for p in &mut c.pats { p.put(y, &Pat::Var(n)) }
        for m in &mut c.members { if *m == y { *m = n } }
    }
    for p in &mut c.pats { p.put(x, &pat) }
    let (f, g) = sorted(t, &from, &to);
    (c.e, c.p) = (t.cx.subst(c.e, &f, &g), t.cx.subst(c.p, &f, &g));
    for k in 0..c.args.len() { c.args[k] = t.cx.subst(c.args[k], &f, &g) }
    for k in 0..c.calls.len() { c.calls[k] = (t.cx.subst(c.calls[k].0, &f, &g), c.calls[k].1.iter().map(|&y| t.cx.subst(y, &f, &g)).collect()) }
    for k in 0..c.todo.len() { c.todo[k] = (t.cx.subst(c.todo[k].0, &f, &g), t.cx.subst(c.todo[k].1, &f, &g)) }
    Some(())
}
/// false: two constructors differ.
fn unify(t: &mut Tr, c: &mut Case) -> Option<bool> {
    while let Some((a, b)) = c.todo.pop() {
        if t.cx.is_proof(a) { continue }
        let free = |t: &Tr, x: E, y: E| c.vars.contains(&x) && t.cx.tag(x) == DATA && matches!(t.cx.n(x), Local(..)) && !mentions(t, y, &[x]);
        if free(t, b, a) { solve(t, c, b, a, Pat::Solved)?; continue }
        if free(t, a, b) { solve(t, c, a, b, Pat::Solved)?; continue }
        let ((f, xs), (g, ys)) = (t.cx.spine(a), t.cx.spine(b));
        match (t.cx.head_const(f).map(|k| (k, &decl(k).kind)), t.cx.head_const(g).map(|k| (k, &decl(k).kind))) {
            (Some((k, &Kind::Ctor { params, .. })), Some((l, Kind::Ctor { .. }))) => { if k != l { return Some(false) } c.todo.extend(xs[params..].iter().copied().zip(ys[params..].iter().copied()).rev()) }
            _ => return None, // antt deletes no equation
        }
    }
    Some(true)
}
/// The variable that e takes apart next, after the steps at its head.
fn step(t: &mut Tr, c: &mut Case) -> Option<Cases> {
    for _ in 0..100 {
        c.e = simplify(t, c.e);
        let (h, xs) = t.cx.spine(c.e);
        c.e = match t.cx.n(h) {
            Lam(..) if !xs.is_empty() && (matches!(t.cx.n(xs[0]), Local(..)) || t.cx.is(xs[0], "PProd.mk")) => t.cx.beta(h, &xs),
            Const(k, _) if k == t.known.id && xs.len() >= 2 => t.cx.beta(xs[1], &xs[2..]),
            Const(k, _) if matches!(show(k), "Eq.ndrec" | "Eq.rec") && xs.len() >= 6 && t.soft(xs[1], xs[4]) => t.cx.beta(xs[3], &xs[6..]),
            Const(k, ls) => match rule(k)? {
                R::Inline => inline(t, k, ls, &xs, R::Inline)?,
                R::Brec => induction(t, c.e, k, ls, &xs, c.p, false).or_else(|| induction(t, c.e, k, ls, &xs, c.p, true))?,
                how @ (R::Cases | R::Rec | R::RecOn) => {
                    let mut cs = Cases::of(t, k, ls, how, &xs)?;
                    let (u, ys) = t.cx.spine(cs.major);
                    if let Const(k, l) = t.cx.n(u) { if let Some(b) = crate::kernel::boxed(k).filter(|b| b.unwrap == k && ys.len() == b.n + 1 && c.vars.contains(&ys[b.n])) {
                        let (w, f) = (cs.major_type(t), t.cx.mk(Const(b.wrap, l)));
                        let y = t.fresh(u32::MAX, w, DATA, &[&c.vars[..], &[c.e, c.p]].concat());
                        let v = t.cx.apps(f, &[&ys[..b.n], &[y]].concat());
                        let mut n = c.clone();
                        n.vars.push(y);
                        solve(t, &mut n, ys[b.n], v, Pat::Out(Box::new(Pat::Var(y))))?;
                        *c = n;
                        continue;
                    } }
                    while let Some(&y) = t.cx.head_const(cs.major).filter(|&k| env().casts.contains(&k) && crate::kernel::boxed(k).is_none()).and(t.cx.spine(cs.major).1.last()) { cs.major = y }
                    if let Some(b) = iota(t, &cs) { b } else { return (c.vars.contains(&cs.major) && (t.cx.tag(cs.major) == DATA || c.members.contains(&cs.major) && !cs.inductive())).then_some(cs) }
                }
                _ => return None,
            },
            _ => return None,
        }
    }
    None
}
/// hyp: the shape of the hypotheses, if cs is an induction.
fn split(t: &mut Tr, c: &Case, cs: &Cases, hyp: Option<Sh>) -> Option<Vec<Case>> {
    let x = cs.major;
    let w = cs.major_type(t);
    if !t.soft(t.cx.local_type(x), w) { return None }
    let (h, ps) = t.cx.spine(w);
    let Const(i, ls) = t.cx.n(h) else { return None };
    let d = ind(i)?;
    if d.structure_like() || d.nested > 0 || ps.len() != d.params + d.indices { return None }
    let family = if c.members.contains(&x) { let u = t.use_sig(i, ls).0; Some(crate::ind::family_tags(t, u.item)?) } else { None };
    let mut r = vec![];
    for (j, &k) in d.ctors.iter().enumerate() {
        let s = t.use_sig(k, ls).1;
        let mut ty = t.cx.const_type(k, ls);
        for _ in 0..d.params { let Pi(_, b) = t.cx.n(ty) else { return None }; ty = b }
        let (mut end, mut fs, mut es, mut m) = (t.cx.inst(ty, &ps[..d.params]), vec![], [&c.vars[..], &[c.e, c.p]].concat(), cs.minors[j]);
        while let Pi(a, b) = t.cx.n(end) {
            let tag = if let Some(f) = &family { f[j][fs.len()].unwrap_or(proof_tag(EL)) } else if let PK::Proof(h) = s.params[d.params + fs.len()].kind { proof_tag(h) } else { DATA };
            let y = field(t, &mut m, end, a, tag, &mut es);
            fs.push(y);
            end = t.cx.inst(b, &[y]);
        }
        let mut n = c.clone();
        n.vars.extend(&fs);
        if let Some(f) = &family { n.members.extend(fs.iter().zip(&f[j]).filter(|x| x.1.is_none()).map(|x| *x.0)) }
        if let Some(h) = hyp {
            let mut ys = fs.clone();
            for &f in &fs {
                let (g, zs) = t.cx.spine(t.cx.local_type(f));
                if t.cx.head_const(g) != Some(i) { continue }
                let at = [&zs[d.params..], &[f]].concat();
                let q = t.cx.beta(cs.motive, &at);
                if !t.has_shape(h, q) { return None }
                let y = field(t, &mut m, u32::MAX, q, proof_tag(h), &mut es);
                ys.push(y); n.vars.push(y); n.calls.push((y, at));
            }
            n.e = t.cx.beta(cs.minors[j], &[&ys[..], &cs.extra].concat());
        }
        let f = t.cx.mk(Const(k, ls));
        let made = t.cx.apps(f, &[&ps[..d.params], &fs[..]].concat());
        // x goes first, and the indices follow it through the substitutions
        n.todo = ps[d.params..].iter().copied().zip(t.cx.spine(end).1[d.params..].iter().copied()).rev().collect();
        solve(t, &mut n, x, made, Pat::Con(k, ls, fs.iter().map(|&f| Pat::Var(f)).collect()))?;
        if unify(t, &mut n)? { r.push(n) }
    }
    Some(r)
}
fn text(t: &mut Tr, p: &Pat, vs: &mut Vec<V>, cons: &mut Vec<String>) -> Option<String> {
    match p {
        Pat::Var(x) => { vs.push(t.v(*x, false)); Some("$".into()) }
        Pat::Solved => Some("_".into()),
        Pat::Out(p) => { let s = text(t, p, vs, cons)?; Some(format!("(record\u{2}{{\u{2}out\u{2}=\u{2}{s}\u{2}}})")) }
        Pat::Con(k, ls, ps) => {
            let u = t.use_sig(*k, *ls).0;
            let raw = match crate::base::row(u.item, "main") { Some(r) if r.open == "con" => r.antt.clone(), _ => crate::rec::con_name(t, *k, u.item)? };
            let s = crate::note::pattern(t, &raw).map_or(raw, String::from);
            if !cons.contains(&s) { cons.push(s.clone()) }
            let mut fs = vec![];
            for p in ps { fs.push(text(t, p, vs, cons)?) }
            let s = if s.contains('◌') { let mut fs = fs.iter(); s.replace('◌', " ◌ ").split_whitespace().map(|w| if w == "◌" { fs.next().map_or("_", |f| f) } else { w }).collect::<Vec<_>>().join("\u{2}") } else { [&[s], &fs[..]].concat().join("\u{2}") };
            Some(if fs.is_empty() { s } else { format!("({s})") })
        }
    }
}
/// b proves r in the shape s, under the binders xs of the signature.
pub fn theorem(t: &mut Tr, name: &str, sig: &Sig, xs: &[E], b: E, r: E, s: Sh) -> Option<A> { clauses(t, name, Some(sig), xs, &[], b, r, s) }
/// A part beside the predicate of w, at its arguments.
fn part(t: &mut Tr, w: E, name: &'static str, more: &str) -> Option<A> {
    let w = t.cx.whnf_core(w);
    let (f, xs) = t.cx.spine(w);
    let Const(i, ls) = t.cx.n(f) else { return None };
    let (n, (u, s), ty) = (ind(i)?.params, t.use_sig(i, ls), t.cx.const_type(i, ls));
    let g = t.name(u.item, name);
    let g = t.l.o.global(&g, &[&u.alevels[..], more].iter().filter(|x| !x.is_empty()).copied().collect::<Vec<_>>().join(", "));
    if name != "data" { return Some(t.telescope(g, ty, &s, &s.takes, &xs, true).0) }
    let (g, rest) = t.telescope(g, ty, &s, &s.takes, &xs[..n], false);
    Some(t.first_apply(g, rest, &xs[n..]))
}
/// Cases on a value of an indexed type inside a proof, as a helper under where. It takes what the cases move, and all that the left side does not bind.
pub fn helper(t: &mut Tr, e: E, c: &Cases, p: E, s: Sh) -> Option<A> {
    let top = t.l.dec.elim.scope.clone()?;
    let key = t.site(e, "match")?;
    let (w, mut c, mut e, proof) = (c.major_type(t), c.clone(), e, c.major);
    let family = t.cx.is_prop(w);
    if family { c.major = t.fresh(u32::MAX, w, proof_tag(EL), &[e, p]); e = c.term(t) }
    let (mut all, mut todo, mut seen) = (vec![], vec![e, p], Set::default());
    while let Some(y) = todo.pop() { if t.cx.level(y) > 0 && seen.insert(y) { match t.cx.n(y) { Local(_, a, _) => { all.push(y); todo.push(a) } LetLocal(..) => return None, n => { n.map(|z, _| { todo.push(z); z }); } } } }
    all.sort_by_key(|&y| t.cx.level(y));
    let (mut xs, moved) = (vec![], [&c.idx[..], &[c.major]].concat());
    for y in all { if !top.contains(&y) || moved.iter().any(|&m| mentions(t, m, &[y]) && t.cx.tag(y) == DATA && !c.ps.iter().any(|&q| mentions(t, q, &[y]))) || mentions(t, t.cx.local_type(y), &xs) { xs.push(y) } }
    if xs.iter().any(|&y| t.cx.tag(y) == UNBUNDLED) { return None }
    let body = clauses(t, "", None, &xs, if family { &xs[xs.len() - 1..] } else { &[] }, e, p, s);
    t.l.dec.elim.scope = Some(top);
    let (body, mut ty) = (body?, t.form_ty(s, p));
    for &y in xs.iter().rev() { let (v, a) = (t.v(y, false), if family && y == c.major { part(t, w, "data", "")? } else { t.local_ty(y, false) }); ty = t.l.o.mk(AN::Pi(Mode::Explicit, v, a, ty)) }
    let (v, ys) = (t.l.o.new_var("go", 1), xs.iter().map(|&y| t.var(y, false)).collect::<Vec<A>>());
    t.l.dec.elim.helpers.push((v, ty, body));
    let f = t.l.o.var(v);
    let mut r = t.l.o.apps(f, &ys[..ys.len() - family as usize]);
    if family {
        let (l, goal, m, h) = (t.form_lev(s, p), t.form_ty(s, p), mere(t, s, p)?, t.check(proof, w, EL));
        let f = part(t, w, "open", &l)?;
        let f = t.l.o.named(f, Mode::Implicit, "Goal", goal);
        let f = t.l.o.named(f, Mode::Inst, "mGoal", m);
        r = t.l.o.apps(f, &[h, r])
    }
    Some(t.mark(key, r))
}
/// The proof a under the helpers that it calls.
pub fn with_helpers(t: &mut Tr, mut a: A) -> A {
    let mut free = t.l.o.variables(&[a]);
    for (v, ty, b) in t.l.dec.elim.helpers.clone().into_iter().rev() { if free.contains(&v) { free.extend(t.l.o.variables(&[b])); a = t.l.o.mk(AN::Let(v, ty, b, a)) } }
    a
}
fn clauses(t: &mut Tr, name: &str, sig: Option<&Sig>, xs: &[E], members: &[E], b: E, r: E, mut s: Sh) -> Option<A> {
    let mut c = Case { vars: xs.to_vec(), pats: xs.iter().map(|&x| Pat::Var(x)).collect(), args: xs.to_vec(), e: b, p: r, todo: vec![], calls: vec![], members: members.to_vec() };
    while let (Shape::Pi(d, k), Pi(a, q)) = (t.shape(s), t.cx.n(c.p)) {
        let named = if let Lam(..) = t.cx.n(c.e) { c.e } else { c.p };
        let x = t.fresh(named, a, d.map_or(DATA, proof_tag), &[&c.vars[..], &[c.e, c.p]].concat());
        (c.e, c.p, s) = (t.cx.beta(c.e, &[x]), t.cx.inst(q, &[x]), k);
        c.vars.push(x); c.pats.push(Pat::Var(x)); c.args.push(x);
    }
    let (all, mut moving, mut forded) = (c.vars.clone(), vec![], false);
    let (mut todo, mut leaves, mut splits, mut indexed) = (vec![c], vec![], Set::default(), false);
    while let Some(mut c) = todo.pop() {
        if todo.len() + leaves.len() > 80 { return None }
        let more = step(t, &mut c).and_then(|cs| {
            let mut hyp = None;
            if cs.inductive() {
                // only at the top, over variables that nothing else names
                let ys = [&cs.idx[..], &[cs.major], &cs.extra].concat();
                if sig.is_none() || !splits.is_empty() || ind(cs.ind)?.reflexive || (1..ys.len()).any(|k| ys[..k].contains(&ys[k])) || [&cs.ps[..], &[cs.motive], &cs.minors].concat().iter().any(|&e| mentions(t, e, &ys)) { return None }
                if all.iter().any(|&y| !ys.contains(&y) && (mentions(t, t.cx.local_type(y), &ys) || !xs.contains(&y))) { return None }
                moving = ys.iter().map(|y| all.iter().position(|x| x == y)).collect::<Option<Vec<usize>>>()?;
                hyp = Some(cs.extra.iter().rev().fold(s, |r, &y| { let g = t.cx.tag(y); t.sh(Shape::Pi((g > 1).then(|| g - 2), r)) }));
                if cs.extra.iter().any(|&y| t.cx.tag(y) == UNBUNDLED) { return None }
            }
            forded = cs.extra.first().is_some_and(|&x| t.cx.is(x, "Eq.refl") || t.cx.is(x, "rfl"));
            Some((cs.major, !cs.idx.is_empty(), split(t, &c, &cs, hyp)?))
        });
        match more {
            Some((x, family, cs)) if !cs.is_empty() => {
                indexed |= family && (sig.is_some() || forded);
                splits.insert(c.pats.iter().position(|p| matches!(p, Pat::Var(y) if *y == x)).unwrap_or(99));
                todo.extend(cs.into_iter().rev())
            }
            Some((x, ..)) => { indexed = true; leaves.push((c, Some(x))) }
            None => leaves.push((c, None)),
        }
    }
    if !indexed && (sig.is_none() || splits.len() < 2 || leaves.len() < 2) { return None }
    let own = t.cx.konst(crate::level::item_const(t.l.item).0, &[]);
    let key = if sig.is_some() { t.site(own, "match")? } else { t.site(b, "match")? };
    let scope = t.l.dec.elim.scope.clone();
    let (mut out, mut cons) = (vec![], vec![]);
    for (c, empty) in leaves {
        t.l.dec.elim.scope = scope.as_ref().map(|s| s.iter().copied().filter(|y| if sig.is_some() { c.vars.contains(y) } else { !xs.contains(y) }).collect());
        let body = match empty { Some(x) => { let x = t.var(x, false); t.l.o.elim(x, &[], &[]) } None => { let l = t.cx.above(&[&c.vars[..], &[c.e, c.p]].concat()); let e = if c.calls.is_empty() && moving.is_empty() { c.e } else { filled(t, c.e, l)? }; t.check(e, c.p, s) } };
        let mut by = Map::default();
        for (h, at) in &c.calls {
            let (h, deep) = (t.v(*h, false), t.l.o.depth(body) + 2);
            if !t.l.o.variables(&[body]).contains(&h) { continue }
            let ws: Vec<V> = (at.len()..moving.len()).map(|j| t.l.o.new_var("x", deep + j as u32)).collect();
            let mut f = g(t, name);
            for (i, &x) in all.iter().enumerate() {
                let (sig, q) = (sig?, sig?.params.get(i));
                let y = match moving.iter().position(|&j| j == i) { Some(j) if j >= at.len() => t.l.o.var(ws[j - at.len()]), j => { let y = j.map_or(c.args[i], |j| at[j]); if let Local(..) = t.cx.n(y) { t.var(y, false) } else { let a = t.cx.infer(y); crate::clauses::written(t, y, a) } } };
                let y = if moving.contains(&i) && q.is_some_and(|q| q.mode == Mode::Implicit) { t.l.o.raw("ikeep$", &[y]) } else { y };
                f = match q { Some(q) => t.l.o.named(f, q.mode, &q.name, y), None => t.l.o.app(f, y) };
                if let Some(q) = q.filter(|_| sig.takes[i]) { let k = t.var(x, true); f = t.l.o.named(f, q.code_mode, &q.code, k) }
            }
            by.insert(h, t.l.o.lams(&ws, f));
        }
        if unfolds(t, body, &by) { return None }
        for &m in c.members.iter().filter(|m| c.vars.contains(m) && empty != Some(**m)) { let (f, v, x) = (part(t, t.cx.local_type(m), "close", "")?, t.v(m, false), t.var(m, false)); by.insert(v, t.l.o.app(f, x)); }
        let body = t.l.o.subst(body, &by, 0, &mut Map::default());
        let (mut w, mut vs, mut n) = (String::from("\u{1}"), vec![], 0);
        for (i, p) in c.pats.iter().enumerate() {
            let q = sig.and_then(|s| s.params.get(i));
            if matches!(p, Pat::Var(x) if q.is_some() && t.v(xs[i], false) == t.v(*x, false)) { for _ in 0..1 + sig?.takes[i] as usize { w.push_str(&format!(" @{n}")); n += 1 } continue }
            let s = text(t, p, &mut vs, &mut cons)?;
            w.push_str(&match q.map(|q| (q.mode, &q.name)) { Some((Mode::Implicit, x)) => format!(" {{{x}\u{2}=\u{2}{s}}}"), Some((Mode::Inst, x)) => format!(" ⦃{x}\u{2}=\u{2}{s}⦄"), _ => format!(" {s}") });
            n += 1;
        }
        let (f, body) = (g(t, &w), t.mark(key, body));
        out.push(t.l.o.case(f, &"x".repeat(vs.len()), &vs, body));
    }
    t.l.dec.elim.scope = scope;
    let (f, cons): (A, Vec<A>) = (g(t, crate::clauses::CLAUSES), cons.iter().map(|c| t.l.o.global(&format!("\u{3}{c}"), "")).collect());
    Some(t.l.o.elim(f, &cons, &out))
}
