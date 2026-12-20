// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A definition by structural recursion as clauses, in place of brecOn; and its eq_def by the same cases.
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::rec::ALT;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::{LazyLock, RwLock};

/// The mark of a body that is clauses: an elim of this name, with the constructors for motives and a template for each case's head.
/// In a template @i is the binder i as it stands, and $ a variable of the pattern.
pub const CLAUSES: &str = "\u{1}clauses";
/// The local that stands for the function at its fixed parameters, and what each binder of a call is given.
#[derive(Clone)]
pub struct Me { pub x: E, head: A, args: Vec<(Mode, String, Result<A, usize>)>, n: usize, kinds: Vec<PK>, at: Option<A>, /** the indices come first */ k: usize }
static DONE: LazyLock<RwLock<Set<ItemId>>> = LazyLock::new(Default::default);
pub fn done(i: ItemId) -> bool { DONE.read().unwrap().contains(&i) }
pub fn mark(i: ItemId) { DONE.write().unwrap().insert(i); }
/// These keep Lean's form.
pub fn off(c: Name) -> bool {
    static NOT: LazyLock<Set<String>> = LazyLock::new(|| include_str!("../base/NOCLAUSE.txt").lines().map(String::from).collect());
    NOT.contains(show(c)) || NOT.contains("*")
}

/// The argument that gets smaller, with the constructors of the patterns.
pub fn written(tr: &mut Tr, x: E, a: E) -> A {
    let (h, xs) = tr.cx.spine(x);
    let Const(k, ls) = tr.cx.n(h) else { return tr.first_arg(x, a) };
    let Kind::Ctor { params, ind, .. } = decl(k).kind else { return tr.first_arg(x, a) };
    if crate::table::held() && matches!(&decl(ind).kind, Kind::Ind(i) if i.structure_like()) { return tr.first_arg(x, a) }
    let u = tr.use_sig(k, ls).0;
    let was = std::mem::take(&mut tr.l.rec.on);
    let n = crate::rec::con_name(tr, k, u.item);
    tr.l.rec.on = was;
    let Some(n) = n else { crate::fail!("clauses", "a constructor") };
    let mut f = tr.l.o.global(&n, "");
    for &y in &xs[params..] { let y = if let Local(..) = tr.cx.n(y) { tr.var(y, false) } else { let t = tr.cx.infer(y); written(tr, y, t) }; f = tr.l.o.app(f, y) }
    f
}
/// The proof a of p with variables for its recursive calls, so that it can be a lemma; then at the calls.
pub fn over_calls(tr: &mut Tr, a: E, p: E, s: Sh) -> Option<A> {
    let me = tr.l.rec.me.clone()?;
    fn go(cx: &mut Cx, e: E, me: &Me, top: u32, found: &mut Vec<(E, E)>, seen: &mut Map<E, E>) -> E {
        if cx.level(e) < cx.level(me.x) { return e }
        if let Some(&r) = seen.get(&e) { return r }
        let (h, xs) = cx.spine(e);
        let r = if h == me.x && xs.len() == me.n && cx.loose(e) == 0 {
            let t = cx.infer(e);
            let t = cx.head_beta(t);
            let x = cx.local(top + found.len() as u32, t, DATA);
            found.push((e, x));
            x
        } else { let m = cx.n(e).map(|x, _| go(cx, x, me, top, found, seen)); cx.remk(e, m) };
        seen.insert(e, r);
        r
    }
    let (top, mut found, mut seen) = (tr.cx.above(&[a, p]), vec![], Map::default());
    let (a, p) = (go(&mut tr.cx, a, &me, top, &mut found, &mut seen), go(&mut tr.cx, p, &me, top, &mut found, &mut seen));
    if found.is_empty() { return None }
    let h = tr.proof_arg(a, p, s);
    let by: Map<V, A> = found.iter().map(|&(e, x)| (tr.v(x, false), tr.val(e))).collect();
    Some(crate::ind::subst(&mut tr.l.o, h, &by))
}
/// Added to the place of a type, for its code.
const CODE: usize = 1000;
/// A recursive call.
pub fn call(tr: &mut Tr, xs: &[E], want: Want) -> A {
    let me = tr.l.rec.me.clone().unwrap();
    if xs.len() < me.n { crate::fail!("clauses", "a call lacks arguments") }
    let (mut t, mut ys, mut codes) = (tr.cx.local_type(me.x), vec![], Map::default());
    for &x in &xs[..me.n] { let Pi(a, b) = tr.cx.n(t) else { crate::fail!("clauses", "the type of a call") }; let y = if ys.len() == me.k { written(tr, x, a) } else if let PK::Type { arity, .. } = me.kinds[ys.len()] {
        if me.args.iter().any(|y| y.2 == Err(ys.len() + CODE)) { codes.insert(ys.len() + CODE, tr.family_arg(x, a, arity, Want::Code)); }
        tr.family_arg(x, a, arity, Want::Ty)
    } else if let PK::Proof(s) = me.kinds[ys.len()] { tr.proof_arg(x, a, s) } else { tr.first_arg(x, a) }; ys.push(y); t = tr.cx.inst(b, &[x]); t = tr.cx.head_beta(t) }
    // antt reads the argument of recursion off the text, so it stays written
    if me.args.iter().any(|y| y.0 == Mode::Implicit && y.2 == Err(me.k)) { ys[me.k] = tr.l.o.raw("ikeep$", &[ys[me.k]]) }
    let f = me.args.iter().fold(me.head, |f, (m, n, x)| tr.l.o.named(f, *m, n, x.unwrap_or_else(|k| if k >= CODE { codes[&k] } else { ys[k] })));
    let f = me.at.map_or(f, |i| tr.l.o.app(f, i));
    let r = tr.first_apply(f, t, &xs[me.n..]);
    tr.unbundle(r, want)
}

/// A term that Lean's unfolding has left of a function that is given by clauses, as a call of it.
pub fn fold(tr: &mut Tr, e: E) -> Option<E> { fold_at(tr, e).map(|r| r.0) }
/// With the place of the argument that gets smaller.
pub fn fold_at(tr: &mut Tr, e: E) -> Option<(E, usize)> {
    let (h, xs) = tr.cx.spine(e);
    let indices = |t: &str| match &decl(find(t)?).kind { Kind::Ind(i) => Some((i.params, i.indices)), _ => None };
    let peel = |cx: &Cx, mut f: E| { while let Lam(_, b) = cx.n(f) { f = b } let (h, mut xs) = cx.spine(f); xs.truncate(xs.iter().position(|&x| cx.loose(x) > 0).unwrap_or(xs.len())); (h, xs) };
    // the step, the indices with the value, and the other arguments; or the step at all of these
    let (f, at): (E, Option<(Vec<E>, &[E])>) = match tr.cx.n(h) {
        Const(c, _) if decl(c).aux_rec && show(c).ends_with(".brecOn") => {
            if show(level::item_mask(tr.l.item).0).ends_with(".nat_eq") { return None }
            let (p, k) = indices(show(c).strip_suffix(".brecOn")?)?;
            (*xs.get(p + k + 2)?, Some((xs[p + 1..p + k + 2].to_vec(), &xs[p + k + 3..])))
        }
        Const(c, _) if show(c).ends_with("._f") => (e, None),
        n => {
            let (x, rest) = match n { Proj(s, 0, x) if show(s) == "PProd" => (x, &xs[..]), Const(c, _) if show(c) == "PProd.fst" && xs.len() >= 3 => (xs[2], &xs[3..]), _ => return None };
            fn part(cx: &Cx, x: E) -> E {
                let Proj(s, i, y) = cx.n(x) else { return x };
                let y = part(cx, y);
                if show(s) == "PProd" && cx.is(y, "PProd.mk") { cx.spine(y).1.get(2 + i as usize).map_or(x, |&z| part(cx, z)) } else { x }
            }
            let (r, ys) = tr.cx.spine(part(&tr.cx, x));
            let Const(r, _) = tr.cx.n(r) else { return None };
            if show(r) == "PProd.mk" && ys.len() == 4 { let e = tr.cx.beta(ys[2], rest); return fold_at(tr, e) }
            match &decl(r).kind {
                Kind::Rec(d) if ys.len() == d.major() + 1 && d.minors > 0 => {
                    let mut f = ys[d.major() - d.indices - 1];
                    while let Lam(_, b) = tr.cx.n(f) { f = b }
                    (*tr.cx.spine(f).1.get(2)?, Some((ys[d.major() - d.indices..].to_vec(), rest)))
                }
                _ => { let (p, k) = indices(show(r).strip_suffix(".brecOn.go")?)?; if ys.len() != p + k + 3 { return None } (ys[p + k + 2], Some((ys[p + 1..p + k + 2].to_vec(), rest))) }
            }
        }
    };
    let (f, given) = peel(&tr.cx, f);
    let Const(f, ls) = tr.cx.n(f) else { return None };
    let c = find(show(f).strip_suffix("._f")?)?;
    if decl(c).levels != decl(f).levels || level::item_mask(tr.l.item).0 == c || !matches!(decl(c).kind, Kind::Def(..)) { return None }
    let u = tr.use_sig(c, ls).0;
    if !DONE.read().unwrap().contains(&u.item) && crate::base::twin(u.item).is_none() { return None }
    let t = tr.cx.const_type(c, ls);
    let (ps, _) = tr.cx.open_pis(t, 1 << 20, env().binders(decl(c).ty).len());
    let v = tr.cx.const_value(c, ls)?;
    let (mut v, mut ps) = (tr.cx.beta(v, &ps), ps);
    while let Lam(d, b) = tr.cx.n(v) { let y = tr.cx.local((1 << 20) + ps.len() as u32, d, 0); ps.push(y); v = tr.cx.inst(b, &[y]) }
    let (b, a) = tr.cx.spine(v);
    let k = indices(show(tr.cx.head_const(b)?).strip_suffix(".brecOn")?)?.1;
    let step = a.iter().position(|&y| matches!(tr.cx.n(peel(&tr.cx, y).0), Const(g, _) if g == f))?;
    let fixed = peel(&tr.cx, a[step]).1;
    let n = fixed.len();
    let (major, rest) = match at {
        Some(x) => x,
        None => {
            let below = *xs.get(n + k + 1)?;
            let mut x = below;
            while let Some(y) = tr.cx.spine(x).1.get(2).copied().filter(|_| tr.cx.is(x, "PProd.mk")) { x = y }
            if !tr.cx.is_ctor_app(xs[n + k]) || !tr.cx.head_const(x).is_some_and(|r| matches!(decl(r).kind, Kind::Rec(_)) || show(r).ends_with(".brecOn.go")) { return None }
            (xs[n..=n + k].to_vec(), &xs[n + k + 2..])
        }
    };
    if given.len() < n || rest.len() < a.len() - step - 1 { return None }
    let from = [&fixed[..], &a[step - 1 - k..step], &a[step + 1..]].concat();
    let to = [&given[..n], &major[..], rest].concat();
    let args: Vec<E> = ps.iter().map(|p| from.iter().position(|y| y == p).map(|k| to[k])).collect::<Option<_>>()?;
    let h = tr.cx.mk(Const(c, ls));
    Some((tr.cx.apps(h, &[&args[..], &to[from.len()..]].concat()), ps.iter().position(|&p| p == a[step - 1])?))
}

struct Plan { ind: Name, go: Option<Name>, /** the recursor at its parameters, motive and minor premises */ rec: E, me: E, n: usize, k: usize, pprod: Name }
enum Step { Leaf(E), Split(E) }
enum Pair { Both(E, E), /** the indices and the value */ At(Vec<E>), Stuck(E), No }
pub fn iota(cx: &mut Cx, d: &Rec, c: Name, ls: Ls, xs: &[E]) -> Option<E> {
    let (k, fs) = cx.spine(*xs.get(d.major())?);
    let Const(k, _) = cx.n(k) else { return None };
    let rule = d.rules.iter().find(|r| r.ctor == k)?;
    let Kind::Ctor { params, fields, .. } = decl(k).kind else { return None };
    if fs.len() != params + fields { return None }
    let own = cx.ls(ls);
    let f = cx.import(rule.rhs, &decl(c).levels, &own);
    Some(cx.beta(f, &[&xs[..d.params + d.motives + d.minors], &fs[params..], &xs[d.major() + 1..]].concat()))
}
impl Plan {
    fn projection(&self, cx: &Cx, e: E) -> Option<(u32, E, Vec<E>)> {
        let (h, xs) = cx.spine(e);
        match cx.n(h) {
            Proj(s, i, x) if s == self.pprod => Some((i, x, xs)),
            Const(c, _) if xs.len() >= 3 && matches!(show(c), "PProd.fst" | "PProd.snd") => Some(((show(c) == "PProd.snd") as u32, xs[2], xs[3..].to_vec())),
            _ => None,
        }
    }
    /// stop: the recursor stays as it is.
    fn pair(&self, cx: &mut Cx, e: E, stop: bool) -> Pair {
        let e = cx.head_beta(e);
        if let Some((i, x, xs)) = self.projection(cx, e) {
            return match self.pair(cx, x, false) { Pair::Both(a, b) => { let r = cx.beta(if i == 0 { a } else { b }, &xs); self.pair(cx, r, stop) } Pair::At(t) if i == 1 => Pair::Stuck(t[self.k]), Pair::Stuck(t) => Pair::Stuck(t), _ => Pair::No };
        }
        let (h, xs) = cx.spine(e);
        let Const(c, ls) = cx.n(h) else { return Pair::No };
        if show(c) == "PProd.mk" && xs.len() == 4 { return Pair::Both(xs[2], xs[3]) }
        if Some(c) == self.go { let v = cx.const_value(c, ls).unwrap(); let r = cx.beta(v, &xs); return self.pair(cx, r, stop) }
        let Kind::Rec(d) = &decl(c).kind else { return Pair::No };
        if xs.len() != d.major() + 1 || xs.len() <= self.k || cx.apps(h, &xs[..xs.len() - 1 - self.k]) != self.rec { return Pair::No }
        let t = xs[xs.len() - 1 - self.k..].to_vec();
        if stop { return Pair::At(t) }
        match iota(cx, d, c, ls, &xs) { Some(r) => self.pair(cx, r, false), None => Pair::At(t) }
    }
    /// The function at t, as λs over its other arguments.
    fn at(&self, cx: &mut Cx, t: &[E], xs: &[E]) -> Option<E> {
        let f = cx.apps(self.me, t);
        if xs.len() + t.len() >= self.n { return Some(cx.apps(f, xs)) }
        if cx.loose(f) > 0 { return None }
        let mut b = cx.local_type(self.me);
        for _ in t { let Pi(_, r) = cx.n(b) else { return None }; b = r }
        let b = cx.inst(b, t);
        let b = cx.head_beta(b);
        let top = cx.above(&[f, b]);
        let (ys, _) = cx.open_pis(b, top, self.n - t.len());
        let e = cx.apps(f, &ys);
        let e = cx.bind(Lam, &ys, e);
        Some(cx.beta(e, xs))
    }
    /// e with calls for the results below. Err: this variable is to be split first.
    fn resolve(&self, cx: &mut Cx, e: E, seen: &mut Map<E, E>) -> Result<E, Option<E>> {
        if let Some(&r) = seen.get(&e) { return Ok(r) }
        deep();
        let r = 'r: {
            if let Some((i, x, xs)) = self.projection(cx, e) {
                match self.pair(cx, x, i == 0) {
                    Pair::Stuck(t) => return Err(Some(t)),
                    Pair::Both(a, b) => { let r = cx.beta(if i == 0 { a } else { b }, &xs); break 'r self.resolve(cx, r, seen)? }
                    Pair::At(t) => {
                        if i == 1 { return Err(Some(t[self.k])) }
                        let mut ys = vec![];
                        for x in xs { ys.push(self.resolve(cx, x, seen)?) }
                        break 'r self.at(cx, &t, &ys).ok_or(None)?;
                    }
                    Pair::No => {}
                }
            }
            if e == self.rec { return Err(None) }
            match cx.n(e) {
                LetLocal(_, _, i) if cx.lets[i as usize].1 == ALT => { let v = cx.lets[i as usize].0; self.resolve(cx, v, seen)? }
                App(..) if matches!(cx.n(cx.head(e)), LetLocal(..)) => { let (h, xs) = cx.spine(e); let LetLocal(_, _, i) = cx.n(h) else { unreachable!() }; let v = cx.lets[i as usize].0; let r = cx.beta(v, &xs); self.resolve(cx, r, seen)? }
                n => { let mut bad = None; let m = n.map(|x, _| match self.resolve(cx, x, seen) { Ok(y) => y, Err(w) => { bad = bad.or(Some(w)); x } }); if let Some(w) = bad { return Err(w) } cx.remk(e, m) }
            }
        };
        seen.insert(e, r);
        Ok(r)
    }
    fn step(&self, tr: &mut Tr, mut e: E, vars: &[E]) -> Option<Step> {
        for _ in 0..200 {
            let (h, xs) = tr.cx.spine(e);
            e = match tr.cx.n(h) {
                Lam(..) if !xs.is_empty() => tr.cx.beta(h, &xs),
                LetLocal(..) if tr.cx.tag(h) == ALT => { let r = crate::rec::alternative_at(tr, h, &xs); return self.leaf(tr, r, vars) }
                Const(c, ls) => match &decl(c).kind {
                    Kind::Rec(d) if xs.len() > d.major() => match iota(&mut tr.cx, d, c, ls, &xs) {
                        Some(r) => r,
                        None if d.indices == 0 && vars.contains(&xs[d.major()]) && !tr.cx.is_proof(xs[d.major()]) => return Some(Step::Split(xs[d.major()])),
                        None => return self.leaf(tr, e, vars),
                    },
                    Kind::Def(..) if show(c).ends_with("._f") && crate::base::all(c).is_empty() => { let v = tr.cx.const_value(c, ls)?; tr.cx.beta(v, &xs) }
                    _ if show(c) == "False.elim" && xs.len() > 2 || show(c) == "absurd" && xs.len() > 4 => {
                        let t = tr.cx.quiet(|cx| cx.infer(e));
                        let t = tr.cx.head_beta(t);
                        let l = tr.cx.quiet(|cx| cx.sort_of(t));
                        let r = if xs.len() > 4 && show(c) == "absurd" { tr.cx.call("absurd", &[l], &[xs[0], t, xs[2], xs[3]]) } else { tr.cx.call("False.elim", &[l], &[t, xs[1]]) };
                        return self.leaf(tr, r, vars);
                    }
                    _ if self.pushed(tr, c, ls, &xs, vars).is_some() => { let r = self.pushed(tr, c, ls, &xs, vars).unwrap(); return self.leaf(tr, r, vars) }
                    _ => match crate::rec::unfold_cases(tr, c, ls, &xs, true) { Some(r) => r, None => return self.leaf(tr, e, vars) },
                },
                _ => return self.leaf(tr, e, vars),
            };
        }
        None
    }
    /// Cases on what is not split, with the further arguments put into the branches.
    fn pushed(&self, tr: &mut Tr, c: Name, ls: Ls, xs: &[E], vars: &[E]) -> Option<E> {
        let Kind::Ind(i) = &decl(find(show(c).strip_suffix(".casesOn")?)?).kind else { return None };
        let n = i.params + 2 + i.ctors.len();
        if i.indices > 0 || xs.len() <= n || vars.contains(&xs[i.params + 1]) || tr.cx.is_ctor_app(xs[i.params + 1]) { return None }
        let Lam(d, mut m) = tr.cx.n(xs[i.params]) else { return None };
        let rest = &xs[n..];
        for &a in rest {
            let Pi(dom, b) = tr.cx.n(m) else { return None };
            if tr.cx.loose(dom) > 0 { return None }
            let top = tr.cx.above(xs);
            let y = tr.cx.local(top, d, DATA);
            let b = tr.cx.inst(b, &[y, a]);
            m = tr.cx.abstr(b, &[y]);
        }
        let motive = tr.cx.remk(xs[i.params], Lam(d, m));
        let l = { let r = tr.cx.inst(m, &[xs[i.params + 1]]); tr.cx.quiet(|cx| cx.sort_of(r)) };
        let mut ys = [&xs[..i.params], &[motive, xs[i.params + 1]]].concat();
        for (j, &k) in i.ctors.iter().enumerate() {
            let Kind::Ctor { fields, .. } = decl(k).kind else { return None };
            let (mut f, mut zs, mut nodes, top) = (xs[i.params + 2 + j], vec![], vec![], tr.cx.above(xs));
            for _ in 0..fields { let Lam(a, b) = tr.cx.n(f) else { return None }; let z = tr.cx.local(top + zs.len() as u32, a, DATA); nodes.push(f); zs.push(z); f = tr.cx.inst(b, &[z]) }
            let b = tr.cx.beta(f, rest);
            let b = match self.step(tr, b, &[])? { Step::Leaf(b) => b, _ => return None };
            let r = tr.cx.bind(Lam, &zs, b);
            let mut w = r;
            for n in nodes { if let Some(&h) = tr.cx.binder.get(&n) { tr.cx.binder.entry(w).or_insert(h); } let Lam(_, b) = tr.cx.n(w) else { break }; w = b }
            ys.push(r);
        }
        let mut own = tr.cx.ls(ls);
        own[0] = l;
        let f = tr.cx.konst(c, &own);
        Some(tr.cx.apps(f, &ys))
    }
    fn leaf(&self, tr: &mut Tr, e: E, vars: &[E]) -> Option<Step> {
        match self.resolve(&mut tr.cx, e, &mut Map::default()) { Ok(r) => Some(Step::Leaf(r)), Err(Some(t)) if vars.contains(&t) => Some(Step::Split(t)), Err(_) => { if logs("clauses") { eprintln!("  left: {}", tr.cx.show(e, 5)) } None } }
    }
}
/// vars: the variables of the patterns, of rising levels; args: what stands for each binder of the telescope.
pub struct Case { pub vars: Vec<E>, pub args: Vec<E> }
pub fn split(tr: &mut Tr, case: &Case, y: E, top: u32) -> Option<Vec<Case>> { split_at(tr, case, y, &[], top) }
/// idx: the indices of y's type, which are variables.
fn split_at(tr: &mut Tr, case: &Case, y: E, idx: &[E], top: u32) -> Option<Vec<Case>> {
    let t = tr.cx.local_type(y);
    let w = tr.cx.whnf(t);
    let (h, ps) = tr.cx.spine(w);
    let Const(j, ls) = tr.cx.n(h) else { return None };
    let Kind::Ind(i) = &decl(j).kind else { return None };
    if i.ctors.is_empty() || ps.len() != i.params + i.indices || ps[i.params..] != *idx { return None }
    let ps = ps[..i.params].to_vec();
    let at = case.vars.iter().position(|&v| v == y || idx.contains(&v))?;
    let top = top.max(tr.cx.above(&case.vars));
    i.ctors.iter().map(|&k| {
        let (_, s) = tr.use_sig(k, ls);
        let mut t = tr.cx.const_type(k, ls);
        for _ in &ps { let Pi(_, b) = tr.cx.n(t) else { return None }; t = b }
        let t = tr.cx.inst(t, &ps);
        let (fs, end) = crate::ind::open_tagged(tr, t, usize::MAX, top, &mut |_, f, _| if let PK::Proof(h) = s.params[i.params + f].kind { proof_tag(h) } else { DATA });
        let f = tr.cx.mk(Const(k, ls));
        let made = tr.cx.apps(f, &[&ps[..], &fs[..]].concat());
        let ends = tr.cx.spine(end).1;
        let (mut from, mut to, mut vars) = (vec![], vec![], [&case.vars[..at], &fs[..]].concat());
        for &z in &case.vars[at..] {
            if let Some(e) = if z == y { Some(made) } else { idx.iter().position(|&v| v == z).map(|k| ends[i.params + k]) } { from.push(z); to.push(e); continue }
            let t = tr.cx.local_type(z);
            let t = tr.cx.subst(t, &from, &to);
            let (l, g) = (top.max(tr.cx.above(&vars)), tr.cx.tag(z));
            let n = tr.cx.local(l, t, g);
            if let Some(&h) = tr.l.hints.get(&z) { tr.l.hints.insert(n, h); }
            from.push(z); to.push(n); vars.push(n);
        }
        let args = case.args.iter().map(|&a| tr.cx.subst(a, &from, &to)).collect();
        Some(Case { vars, args })
    }).collect()
}
pub fn pattern(tr: &mut Tr, e: E, vars: &mut Vec<E>, cons: &mut Vec<String>) -> Option<String> {
    let (h, xs) = tr.cx.spine(e);
    let Const(k, ls) = tr.cx.n(h) else { vars.push(e); return Some("$".into()) };
    let Kind::Ctor { params, ind, .. } = decl(k).kind else { return None };
    if matches!(&decl(ind).kind, Kind::Ind(i) if i.structure_like()) {
        let t = tr.use_sig(ind, ls).0.item;
        if crate::base::is_base(t) && crate::base::row(t, "fields").is_none() || crate::base::made(t).is_some() && !crate::base::view(t) { return None }
        let mut fs = vec![];
        for (i, &x) in xs[params..].iter().enumerate() { let (l, p) = (crate::base::view_labels(t).map_or_else(|| crate::base::field_label(t, i), |l| l[i].into()), pattern(tr, x, vars, cons)?); fs.push(if l == "0" || l == "1" || l == "law" && crate::base::view(t) { if p.starts_with('(') && !p.contains(',') { p[1..p.len() - 1].to_string() } else { p } } else { format!("{l}\u{2}=\u{2}{p}") }) }
        return Some(if show(ind) == "Prod" || crate::base::field_label(t, 0) == "0" && fs.len() > 1 { format!("({})", fs.join(",\u{2}")) } else { format!("(record\u{2}{{\u{2}{}\u{2}}})", fs.join(";\u{2}")) });
    }
    let u = tr.use_sig(k, ls).0;
    let s = crate::rec::con_name(tr, k, u.item)?;
    if !cons.contains(&s) { cons.push(s.clone()) }
    let mut fs = vec![];
    for &x in &xs[params..] { fs.push(pattern(tr, x, vars, cons)?) }
    let s = if s.contains('◌') { let mut fs = fs.iter(); s.replace('◌', " ◌ ").split_whitespace().map(|w| if w == "◌" { fs.next().map_or("_", |f| f) } else { w }).collect::<Vec<_>>().join("\u{2}") } else { [&[s], &fs[..]].concat().join("\u{2}") };
    Some(if fs.is_empty() { s } else { format!("({s})") })
}
/// The variables of a clause's patterns, and its body. Where a pair stores its law in another form, the pattern binds that, and the body reads the law from it.
pub fn bound(tr: &mut Tr, args: &[E], vs: &[E], body: A) -> (Vec<V>, A) {
    let (mut out, mut todo, mut by): (Vec<V>, _, _) = (vs.iter().map(|&x| tr.v(x, false)).collect(), args.to_vec(), Map::default());
    while let Some(e) = todo.pop() {
        let (f, xs) = tr.cx.spine(e);
        let Const(k, ls) = tr.cx.n(f) else { continue };
        let Kind::Ctor { params, ind, .. } = decl(k).kind else { continue };
        todo.extend(&xs[params..]);
        let t = tr.use_sig(ind, ls).0.item;
        if !crate::base::view(t) { continue }
        let h = xs[params + 1];
        let Some(at) = vs.iter().position(|&x| x == h) else { continue };
        let (w, p, s, depth) = (tr.cx.infer(e), tr.cx.local_type(h), tr.cx.tag(h) - proof_tag(0), tr.l.o.vars[out[at] as usize].depth);
        let (law, i, stored) = (crate::ind::made(tr, w, "law", false, "").unwrap(), tr.val(xs[params]), tr.l.o.new_var("h", depth));
        let x = tr.l.o.var(stored);
        let x = crate::ind::viewed(tr, t, i, x);
        let x = tr.l.o.app(law, x);
        let was = std::mem::replace(&mut tr.l.in_proof, true);
        by.insert(std::mem::replace(&mut out[at], stored), tr.coerce(x, EL, p, s, p));
        tr.l.in_proof = was;
    }
    (out, if by.is_empty() { body } else { crate::ind::subst(&mut tr.l.o, body, &by) })
}
fn why<T>(line: u32) -> Option<T> { if logs("clauses") { eprintln!("  line {line}") } None }
/// The cases of c at 'at', which are among the locals xs of a telescope with the signature sig; leaf makes each right side.
fn cases(tr: &mut Tr, c: Name, ls: Ls, at: &[E], xs: &[E], sig: &Sig, all: bool, me: &mut dyn FnMut(&mut Tr, E, &[usize], usize) -> Option<()>, leaf: &mut dyn FnMut(&mut Tr, &[E], E) -> A) -> Option<A> {
    let v = tr.cx.const_value(c, ls).or_else(|| why(line!()))?;
    let v = tr.cx.beta(v, at);
    let (h, a) = tr.cx.spine(v);
    let Const(b, bl) = tr.cx.n(h) else { return why(line!()) };
    let ind = find(show(b).strip_suffix(".brecOn")?).or_else(|| why(line!()))?;
    let Kind::Ind(i) = &decl(ind).kind else { return why(line!()) };
    let k = i.indices;
    if i.all.len() > 1 || i.nested > 0 || a.len() < i.params + 3 + k { return why(line!()) }
    let (motive, idx, major, step, rest) = (a[i.params], &a[i.params + 1..][..k], a[i.params + 1 + k], a[i.params + 2 + k], &a[i.params + 3 + k..]);
    let moving: Vec<E> = [idx, &[major], rest].concat();
    let places: Vec<usize> = moving.iter().map(|y| xs.iter().position(|x| x == y)).collect::<Option<_>>().or_else(|| why(line!()))?;
    if (1..places.len()).any(|k| places[..k].contains(&places[k])) || places.iter().enumerate().any(|(j, &p)| matches!(sig.params[p].kind, PK::Type { .. }) && j <= k) { return why(line!()) }
    let mut vars: Vec<E> = moving.clone();
    vars.sort_by_key(|&x| tr.cx.level(x));
    let free = |cx: &mut Cx, e: E| cx.abstr(e, &vars) == e;
    if !a[..i.params + 1].iter().chain([&step]).all(|&e| free(&mut tr.cx, e)) || !xs.iter().all(|&x| vars.contains(&x) || { let t = tr.cx.local_type(x); free(&mut tr.cx, t) }) { return why(line!()) }
    // what the type's parameters name stands before the indices
    if let Some(&first) = places[..k].iter().min() { if a[..i.params].iter().any(|&p| tr.cx.level(p) as usize > first) || places[..k].iter().any(|&p| p > places[k]) || (1..k).any(|j| places[j - 1] > places[j]) { return why(line!()) } }
    let top = xs.len() as u32 + 1;
    let m = tr.cx.beta(motive, &moving[..=k]);
    let m = tr.cx.bind(Pi, &moving[..=k], m);
    let x = tr.cx.local(top, m, DATA);
    me(tr, x, &places, k).or_else(|| why(line!()))?;
    let mut plan = Plan { ind, go: find(&format!("{}.go", show(b))), rec: 0, me: x, n: moving.len(), k, pprod: named("PProd") };
    let bv = tr.cx.const_value(b, bl).or_else(|| why(line!()))?;
    let start = |tr: &mut Tr, at: &[E]| tr.cx.beta(bv, &[&a[..i.params + 1], at, &[step]].concat());
    let e = start(tr, &moving[..=k]);
    let (_, mut e, _) = plan.projection(&tr.cx, e).or_else(|| why(line!()))?;
    if let (Const(g, gl), ys) = { let (h, ys) = tr.cx.spine(e); (tr.cx.n(h), ys) } { if Some(g) == plan.go { let v = tr.cx.const_value(g, gl).or_else(|| why(line!()))?; e = tr.cx.beta(v, &ys) } }
    let mut f = e;
    for _ in 0..=k { let App(g, _) = tr.cx.n(f) else { return why(line!()) }; f = g }
    if !matches!(tr.cx.head_const(f).map(|r| &decl(r).kind), Some(Kind::Rec(d)) if d.ind == plan.ind) { return why(line!()) }
    plan.rec = f;
    let bs = env().binders(decl(c).ty);
    for (k, &x) in at.iter().enumerate() { if let Some(b) = bs.get(k).filter(|b| !show(b.0).contains("._@.")) { tr.l.hints.insert(x, b.0); } }
    let mut todo = split_at(tr, &Case { vars, args: xs.to_vec() }, major, idx, top + 1).or_else(|| why(line!()))?;
    todo.reverse();
    let (mut out, mut cons) = (vec![], vec![]);
    while let Some(case) = todo.pop() {
        if out.len() + todo.len() > 60 { return why(line!()) }
        let at: Vec<E> = places[..=k].iter().map(|&p| case.args[p]).collect();
        let e = start(tr, &at);
        let (_, e, _) = plan.projection(&tr.cx, e).or_else(|| why(line!()))?;
        let Pair::Both(e, _) = plan.pair(&mut tr.cx, e, false) else { return why(line!()) };
        let ys: Vec<E> = places[k + 1..].iter().map(|&p| case.args[p]).collect();
        let e = tr.cx.beta(e, &ys);
        // antt splits the leftmost argument first, so what stands left of the recursion stays whole
        let later: Vec<E> = case.vars.iter().copied().filter(|v| all || !case.args[..places[k]].contains(v) || places[..k].iter().any(|&p| case.args[p] == *v)).collect();
        match plan.step(tr, e, &later).or_else(|| why(line!()))? {
            Step::Split(y) => { let mut more = split(tr, &case, y, top + 1).or_else(|| why(line!()))?; more.reverse(); todo.extend(more) }
            Step::Leaf(e) => {
                let mut body = leaf(tr, &case.args, e);
                let (mut text, mut vs, mut n, mut codes) = (String::from("\u{1}"), vec![], 0, vec![]);
                for (p, q) in sig.params.iter().enumerate() {
                    if !places.contains(&p) && !q.name.is_empty() { for _ in 0..1 + sig.takes[p] as usize { text.push_str(&format!(" @{n}")); n += 1 } continue }
                    let s = if places[..k].contains(&p) { "_".into() } else { pattern(tr, case.args[p], &mut vs, &mut cons)? };
                    text.push_str(&match q.mode { Mode::Explicit => format!(" {s}"), Mode::Implicit => format!(" {{{}\u{2}=\u{2}{s}}}", q.name), Mode::Inst => format!(" ⦃{}\u{2}=\u{2}{s}⦄", q.name) });
                    n += 1;
                    // while the signature is made, a code that is named counts as the binder's own
                    if sig.takes[p] && tr.l.rec.me.as_ref().is_some_and(|m| m.args.iter().all(|a| a.1 != q.code)) { let by = (tr.v(case.args[p], true), tr.var(xs[p], true)); body = crate::ind::subst(&mut tr.l.o, body, &[by].into_iter().collect()) }
                    else if sig.takes[p] { text.push_str(&format!(" ⦃{}\u{2}=\u{2}$⦄", q.code)); codes.push(vs.len()); vs.push(case.args[p]); n += 1 }
                }
                let (own, (mut vs, body)) = (vs.clone(), bound(tr, &case.args, &vs, body));
                for j in codes { vs[j] = tr.v(own[j], true) }
                let g = tr.l.o.global(&text, "");
                out.push(tr.l.o.case(g, &"x".repeat(vs.len()), &vs, body));
            }
        }
    }
    let o = &mut tr.l.o;
    let (g, cons): (A, Vec<A>) = (o.global(CLAUSES, ""), cons.iter().map(|c| o.global(&format!("\u{3}{c}"), "")).collect());
    Some(o.elim(g, &cons, &out))
}
pub fn guarded(tr: &mut Tr, f: impl FnOnce(&mut Tr) -> Option<A>) -> Option<A> {
    let (m, aux, mode) = (tr.cx.mark(), tr.l.aux.len(), tr.cx.k.mode);
    let r = attempt(|| f(tr)).inspect_err(|f| if logs("clauses") { eprintln!("  {} {}", f.kind, f.msg) }).ok().flatten();
    if r.is_none() { tr.cx.drop_to(m); tr.l.give_up(aux); (tr.l.in_proof, tr.cx.k.mode, tr.l.rec.me) = (false, mode, None) }
    r
}
/// The body of the item as clauses. first: the signature is being made, and says nothing yet of the codes that are taken.
pub fn body(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E], first: bool) -> Option<A> { lines(tr, item, sig, xs, first, None, None) }
/// By the same cases, a check that the library's function has each clause; with its result type.
pub fn held(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E]) -> (A, A) {
    let mut result = NONE;
    let body = lines(tr, item, sig, xs, false, None, Some(&mut result)).unwrap();
    tr.l.rec.me = None;
    (result, body)
}
/// The path from the function to Lean's value, for a function that has a twin.
pub fn to_brec(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E], main: &Slot, r: E) -> Option<Slot> {
    let (c, ls) = tr.own(item);
    if !env().twin.contains_key(&c) || tr.open.is_none() || !DONE.read().unwrap().contains(&item) { return None }
    let (i, was) = (tr.l.o.new_var("i", 0), tr.l.rec.me.clone());
    tr.l.forget_data();
    let body = lines(tr, item, sig, xs, false, Some(i), None);
    tr.l.rec.both = Some((crate::base::item_name(item, "brec"), was, tr.l.rec.me.take()));
    tr.l.in_proof = true;
    let v = tr.cx.const_value(c, ls)?;
    let v = tr.cx.beta(v, xs);
    let (f, l, t, b) = (tr.own_global(item, if sig.res == Res::Pred { "code" } else { "main" }), tr.alev(r), tr.ty(r), tr.val(v));
    tr.l.in_proof = false;
    tr.l.forget_data();
    let a = tr.at_vars(f, &main.binders);
    let mut unfolding = main.unfolding.clone();
    if !main.abbrev { unfolding.push(main.name.clone()) }
    Some(Slot { name: crate::base::item_name(item, "brec"), kind: "opaque", result: tr.l.o.call("Path", &l, &[t, a, b]), body: Body::Term(body?), abbrev: false, instance: false, unfolding, ..main.clone() })
}
/// c = c.nat, from the proof that Lean's value of c is c.nat.
pub fn nat_eq(tr: &mut Tr, item: ItemId, r: E, old: A) -> A {
    let Some(c) = show(level::item_mask(item).0).strip_suffix(".nat_eq").and_then(find).filter(|c| DONE.read().unwrap().contains(c)) else { return old };
    let (xs, ls) = (tr.cx.spine(r).1, tr.cx.levels(&[]));
    let v = tr.cx.const_value(c, ls).unwrap();
    let (n, f) = (tr.sig(c).params.len(), tr.name(c, "brec"));
    tr.l.in_proof = true;
    let (l, t, a, b, z) = (tr.alev(xs[0]), tr.ty(xs[0]), tr.val(xs[1]), tr.val(v), tr.val(xs[2]));
    tr.l.in_proof = false;
    let o = &mut tr.l.o;
    let vs: Vec<V> = (0..=n).map(|k| o.new_var(if k == 0 { "i" } else { "x" }, 0)).collect();
    let ys: Vec<A> = vs[1..].iter().chain(&vs[..1]).map(|&v| o.var(v)).collect();
    let p = o.call(&f, "", &ys);
    let p = o.lams(&vs, p);
    tr.at("Eq-trans", &l, &[("{α", t), ("{a", a), ("{b", b), ("{c", z), ("", p), ("", old)])
}
fn lines(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E], first: bool, at: Option<V>, check: Option<&mut A>) -> Option<A> {
    let (c, ls) = tr.own(item);
    if env().twin.contains_key(&c) && !crate::table::has(item) && sig.params.iter().any(|p| p.mode != Mode::Explicit || !matches!(p.kind, PK::Data | PK::Proof(EL))) { return None }
    if decl(c).structural.is_none() || !matches!(sig.res, Res::Data | Res::Pred) || off(c) || !first && !DONE.read().unwrap().contains(&item) { return None }
    let r = guarded(tr, |tr| {
        let mut t = tr.cx.const_type(c, ls);
        for _ in xs { let Pi(_, b) = tr.cx.n(t) else { return None }; t = b }
        // binders that the value has and the written type hides get patterns too; they have no names
        let (named, mut xs, mut sig) = (xs.len(), xs.to_vec(), sig.clone());
        let v = tr.cx.const_value(c, ls)?;
        let (mut v, mut r) = (tr.cx.beta(v, &xs), tr.cx.inst(t, &xs));
        while let (Lam(d, b), true) = (tr.cx.n(v), at.is_none()) {
            let g = tr.first_tag(d);
            let y = tr.fresh(v, d, g, &xs);
            let end = tr.cx.ensure_pi(r).1;
            (v, r) = (tr.cx.inst(b, &[y]), tr.cx.inst(end, &[y]));
            xs.push(y);
            sig.params.push(Param { name: String::new(), mode: Mode::Explicit, kind: if g > 1 { PK::Proof(EL) } else { PK::Data }, ..sig.params.first()?.clone() });
            sig.takes.push(false);
            t = tr.cx.abstr(r, &xs);
        }
        let (xs, sig) = (&xs[..], &sig);
        let (moving, checked) = (std::cell::RefCell::new(vec![]), check.is_some());
        let one = { let z = tr.cx.lmk(LN::Zero); tr.cx.lsucc(z) };
        if let Some(result) = check { let u = tr.cx.call("PUnit", &[one], &[]); let u = tr.cx.bind(Pi, &xs[named..], u); *result = tr.ty(u) }
        cases(tr, c, ls, xs, xs, sig, at.is_some(), &mut |tr, x, places, k| {
            moving.replace(places.to_vec());
            let head = tr.own_global(item, if at.is_some() { "brec" } else if sig.res == Res::Pred { "code" } else { "main" });
            let mut args = vec![];
            for (p, q) in sig.params.iter().enumerate() {
                args.push((q.mode, q.name.clone(), match places.iter().position(|&k| k == p) { Some(k) => Err(k), None => Ok(tr.var(xs[p], false)) }));
                if sig.takes[p] { match places.iter().position(|&k| k == p) { Some(k) => if !first { args.push((q.code_mode, q.code.clone(), Err(k + CODE))) }, None => if !first { args.push((q.code_mode, q.code.clone(), Ok(tr.var(xs[p], true)))) } } }
            }
            tr.l.rec.me = Some(Me { x, head, args, n: places.len(), kinds: places.iter().map(|&p| sig.params[p].kind).collect(), at: at.map(|i| tr.l.o.var(i)), k });
            Some(())
        }, &mut |tr, args, e| {
            let r = tr.cx.inst(t, args);
            let b = tr.data_arg(e, r);
            if !checked { return at.map_or(b, |i| tr.l.o.lam(i, b)) }
            let (me, ys): (E, Vec<E>) = (tr.l.rec.me.as_ref().unwrap().x, moving.borrow().iter().map(|&p| args[p]).collect());
            let (f, tt) = (tr.cx.apps(me, &ys), tr.cx.call("PUnit.unit", &[one], &[]));
            let (f, tt, l, ty) = (tr.val(f), tr.val(tt), tr.alev(r), tr.ty(r));
            let o = &mut tr.l.o;
            let (same, i, x) = (o.call("Path", &l, &[ty, f, b]), o.blank(), o.new_var("same", 0));
            let refl = o.lam(i, f);
            let refl = o.mk(AN::Ann(same, refl));
            o.mk(AN::Let(x, same, refl, tt))
        })
    });
    if first && r.is_some() { DONE.write().unwrap().insert(item); }
    if first && r.is_none() && logs("clauses") { eprintln!("no clauses: {}", show(c)) }
    if !first && r.is_none() { crate::fail!("clauses", "{}", show(c)) }
    r
}
/// The proof of eq_def of a function that is given by clauses, exact and readable.
pub fn eq_def(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E], r: E) -> Option<(A, A)> {
    if !show(level::item_mask(item).0).ends_with(".eq_def") { return None }
    let (h, sides) = tr.cx.spine(r);
    if tr.cx.head_const(h) != Some(tr.known.eq) || sides.len() != 3 { return None }
    let (f, at) = tr.cx.spine(sides[1]);
    let Const(c, ls) = tr.cx.n(f) else { return None };
    let u = tr.use_sig(c, ls).0;
    if !DONE.read().unwrap().contains(&u.item) && (crate::base::twin(u.item).is_none() || decl(c).structural.is_none()) { return None }
    let both = [false, true].map(|short| guarded(tr, |tr| { tr.l.rec.on = short; cases(tr, c, ls, &at, xs, sig, true, &mut |_, _, _, _| Some(()), &mut |tr, args, _| {
        let s: Vec<E> = sides.iter().map(|&e| { let e = tr.cx.abstr(e, xs); tr.cx.inst(e, args) }).collect();
        if !tr.soft(s[1], s[2]) { crate::fail!("clauses", "no refl") }
        if short { return tr.l.o.global("refl", "") }
        tr.l.in_proof = true;
        let (l, t, a) = (tr.alev(s[0]), tr.ty(s[0]), tr.val(s[1]));
        tr.l.in_proof = false;
        tr.at("rfl", &l, &[("{α", t), ("{a", a)])
    }) }));
    tr.l.rec.on = false;
    Some((both[0]?, both[1]?))
}
