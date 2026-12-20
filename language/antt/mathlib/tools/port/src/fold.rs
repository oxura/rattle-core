// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An instance that Mathlib's fast_instance% has unfolded, as the call that was written.
use crate::env::*;
use crate::term::{N::*, *};
use crate::tr::Tr;
use crate::util::*;

#[derive(Default)]
struct M { xs: Vec<E>, got: Map<E, E>, levels: Map<Name, L>, params: Vec<Name> }
impl M {
    fn level(&mut self, cx: &Cx, p: L, l: L) {
        match (cx.ln(p), cx.ln(l)) {
            (LN::Param(u), _) if self.params.contains(&u) => { self.levels.entry(u).or_insert(l); }
            (LN::Succ(a), LN::Succ(b)) => self.level(cx, a, b),
            _ => {}
        }
    }
    /// Binds what it meets; false if types differ.
    fn go(&mut self, cx: &mut Cx, p: E, t: E) -> bool {
        if self.xs.contains(&p) {
            if cx.loose(t) > 0 { return true }
            let had = *self.got.entry(p).or_insert(t);
            return had == t || !matches!(cx.n(cx.local_type(p)), Sort(_)) || cx.quiet(|k| k.defeq(had, t));
        }
        if let (Pi(a, b), Pi(c, d)) | (Lam(a, b), Lam(c, d)) = (cx.n(p), cx.n(t)) { return self.go(cx, a, c) & self.go(cx, b, d) }
        let ((f, xs), (g, ys)) = (cx.spine(p), cx.spine(t));
        let (Const(a, k), Const(b, l)) = (cx.n(f), cx.n(g)) else { return true };
        if a != b || xs.len() != ys.len() { return !matches!((&decl(a).kind, &decl(b).kind), (Kind::Ind(_), Kind::Ind(_))) && cx.level(p) + cx.level(t) > 0 }
        if decl(a).class { for (x, y) in cx.ls(k).into_iter().zip(cx.ls(l)) { self.level(cx, x, y) } }
        let mut ok = true;
        for ((x, y), b) in xs.into_iter().zip(ys).zip(env().binders(decl(a).ty)) { ok &= self.go(cx, x, y) || b.1 == Bi::Inst }
        ok
    }
}
/// λ xs. rfl, if it proves p.
fn by_rfl(t: &mut Tr, p: E) -> Option<E> {
    let top = t.cx.above(&[p]);
    let (xs, r) = t.cx.open_pis(p, top, usize::MAX);
    let (h, s) = t.cx.spine(r);
    let Const(c, ls) = t.cx.n(h) else { return None };
    let (f, at) = if c == t.known.eq { (t.cx.mk(Const(named("Eq.refl"), ls)), 1) } else if c == t.known.iff { (t.cx.call("Iff.refl", &[], &[]), 0) } else { return None };
    if !attempt(|| t.cx.quiet(|k| { k.k.steps = 0; k.defeq(s[at], s[at + 1]) })).unwrap_or(false) { return None }
    let e = t.cx.apps(f, &s[..=at]);
    Some(t.cx.bind(Lam, &xs, e))
}
fn lower(s: &str) -> String { let mut c = s.chars(); c.next().unwrap().to_lowercase().chain(c).collect() }

pub fn instance(t: &mut Tr, own: Name, xs: &[E], b: E, r: E) -> Option<E> {
    let class = t.cx.head_const(r).filter(|&k| decl(k).class)?;
    if !matches!(decl(t.cx.head_const(b)?).kind, Kind::Ctor { .. }) { return None }
    let whole = crate::rec::whole(t, b, 20_000);
    let (mut named, mut pool, mut heads): (Map<&str, Vec<E>>, Vec<E>, Vec<Name>) = (Map::default(), xs.to_vec(), vec![]);
    let (mut todo, mut seen) = (vec![whole], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) { continue }
        if seen.len() > 20_000 { return None }
        let (h, ys) = t.cx.spine(e);
        if let Const(g, _) = t.cx.n(h) {
            let s = show(g);
            let maker = ["Function.Injective.", "Function.Surjective.", "Equiv."].iter().find(|p| s.starts_with(**p)).or(s.contains(".induced").then_some(&""));
            let ctor = matches!(decl(g).kind, Kind::Ctor { .. });
            for (x, &y) in env().binders(decl(g).ty).iter().zip(&ys) {
                if t.cx.loose(y) > 0 { continue }
                if x.1 == Bi::Inst || ctor { pool.push(y) } else if maker.is_some() { named.entry(show(x.0)).or_default().push(y) }
            }
            if let Some(p) = maker {
                let c = show(class).rsplit('.').next().unwrap();
                let name = if p.is_empty() { format!("{}.induced", show(class)) } else { format!("{p}{}", lower(c)) };
                if let Some(k) = find(&name).filter(|k| *k != own && !heads.contains(k)) { heads.push(k) }
            }
        } else if !matches!(t.cx.n(h), Local(..)) { t.cx.n(h).map(|x, _| { todo.push(x); x }); }
        todo.extend(ys);
    }
    let why = |w: &str| if logs("fold") { eprintln!("  fold {}: {w}", show(own)) };
    if heads.is_empty() { return None }
    pool.sort(); pool.dedup();
    let mut types: Vec<(E, E)> = vec![];
    for &x in &pool { let u = t.cx.quiet(|k| k.infer(x)); if t.cx.head_const(u).is_some_and(|k| decl(k).class) || matches!(t.cx.n(u), Pi(..)) { types.push((x, u)) } }
    'head: for g in heads {
        let d = decl(g);
        let fresh: Vec<Name> = d.levels.iter().map(|&u| u | 1 << 31).collect();
        let ls: Vec<L> = fresh.iter().map(|&u| t.cx.lmk(LN::Param(u))).collect();
        let ty = t.cx.import(d.ty, &d.levels, &ls);
        let above = t.cx.above(&[b, r]) + xs.len() as u32;
        let (ps, res) = t.cx.open_pis(ty, above, usize::MAX);
        if t.cx.head_const(res) != Some(class) { why("another class"); continue }
        let bs = env().binders(d.ty);
        let mut m = M { xs: ps.clone(), params: fresh.clone(), ..Default::default() };
        m.go(&mut t.cx, res, r);
        for (i, &p) in ps.iter().enumerate() {
            if bs[i].1 == Bi::Inst || m.got.contains_key(&p) { continue }
            let Some(&y) = named.get(show(bs[i].0)).and_then(|v| v.first()) else { continue };
            if matches!(t.cx.n(t.cx.local_type(p)), Sort(_)) { continue }
            let u = t.cx.quiet(|k| k.infer(y));
            m.got.insert(p, y);
            let want = t.cx.local_type(p);
            m.go(&mut t.cx, want, u);
        }
        for (i, &p) in ps.iter().enumerate() {
            if bs[i].1 != Bi::Inst || m.got.contains_key(&p) { continue }
            let want = t.cx.local_type(p);
            let end = |cx: &Cx, mut e: E| { while let Pi(_, b) = cx.n(e) { e = b } cx.head_const(e) };
            let Some(&(y, _)) = types.iter().find(|x| end(&t.cx, x.1) == end(&t.cx, want) && matches!(t.cx.n(x.1), Pi(..)) == matches!(t.cx.n(want), Pi(..))
                && { let had = (m.got.clone(), m.levels.clone()); m.go(&mut t.cx, want, x.1) || { (m.got, m.levels) = had; false } }) else { why(&format!("no instance of {} for {}", end(&t.cx, want).map_or("", show), show(g))); continue 'head };
            m.got.insert(p, y);
        }
        for &p in &ps {
            let (Some(&y), Sort(l)) = (m.got.get(&p), t.cx.n(t.cx.local_type(p))) else { continue };
            let u = t.cx.quiet(|k| { let u = k.infer(y); k.whnf(u) });
            if let Sort(k) = t.cx.n(u) { m.level(&t.cx, l, k) }
        }
        let Some(ls) = fresh.iter().map(|u| m.levels.get(u).copied()).collect::<Option<Vec<L>>>() else { why("levels"); continue };
        // a law that no proof names as such: another that has its type, or rfl
        let (own_ls, mut ys) = (t.cx.levels(&ls), vec![]);
        let mut rest = t.cx.const_type(g, own_ls);
        for (i, p) in ps.iter().enumerate() {
            let Pi(a, r) = t.cx.n(rest) else { unreachable!() };
            let want = t.cx.inst(a, &ys);
            rest = r;
            let law = t.cx.is_prop(want);
            let fits = |t: &mut Tr, y: E| attempt(|| t.cx.quiet(|k| { k.k.steps = 0; let u = k.infer(y); k.defeq(want, u) })).unwrap_or(false);
            let y = m.got.get(p).copied().filter(|&y| !law || fits(t, y)).or_else(|| if !law { None } else { by_rfl(t, want).or_else(|| named.values().flatten().copied().find(|&y| t.cx.is_proof(y) && fits(t, y))) });
            let Some(y) = y else { why(&format!("{} lacks {}", show(g), show(bs[i].0))); continue 'head };
            ys.push(y);
        }
        let e = t.cx.call(show(g), &ls, &ys);
        let fits = attempt(|| {
            let (mark, mut f) = (t.cx.mark(), t.cx.call(show(g), &ls, &[]));
            for &y in &ys {
                let (u, v) = t.cx.quiet(|k| (k.infer(f), k.infer(y)));
                let Pi(a, _) = t.cx.n(u) else { return false };
                if !if t.cx.is_proof(y) { t.cx.quiet(|k| k.defeq(a, v)) } else { t.cx.defeq(a, v) } { why(&format!("an argument's type: {} ≟ {}", t.cx.show(a, 3), t.cx.show(v, 3))); return false }
                f = t.cx.mk(App(f, y))
            }
            let ok = t.cx.defeq(e, b);
            let trace = t.cx.take(mark);
            let mut items = t.items_of(trace);
            items.retain(|&i| !crate::decl::open_by_mark(crate::level::item_const(i).0));
            let line = t.line(&items);
            if !ok || !line.is_empty() { why(&format!("converts: {ok}, line {line:?}")) }
            ok && line.is_empty()
        });
        if let Ok(true) = fits { return Some(e) }
    }
    None
}

/// Does g rest on c, in c's module?
fn reaches(g: Name, c: Name) -> bool {
    let (mut todo, mut seen) = (vec![g], Set::default());
    while let Some(k) = todo.pop() {
        if k == c { return true }
        let d = decl(k);
        if d.module != decl(c).module || !seen.insert(k) { continue }
        todo.extend(env().constants(d.ty));
        if let Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) = d.kind { todo.extend(env().constants(v)) }
    }
    false
}
/// A value made by constructors, with S.ofDefaults wherever Lean took the defaults.
pub fn defaults(t: &mut Tr, own: Name, b: E) -> Option<E> {
    /// Binds the variables of p to the parts of x; what is no variable and no constructor goes to rest.
    fn go(t: &mut Tr, p: E, x: E, ps: &[E], got: &mut Map<E, E>, rest: &mut Vec<(E, E)>) {
        if ps.contains(&p) { got.entry(p).or_insert(x); return }
        let (f, xs) = t.cx.spine(p);
        let Some(&Kind::Ctor { ind, params, fields, .. }) = t.cx.head_const(f).map(|k| &decl(k).kind).filter(|_| !t.cx.is_proof(p)) else { if !t.cx.is_proof(p) { rest.push((p, x)) } return };
        let (g, ys) = t.cx.spine(x);
        let made = t.cx.head_const(g) == t.cx.head_const(f) && ys.len() == params + fields;
        for i in 0..fields { let y = if made { ys[params + i] } else { t.cx.mk(Proj(ind, i as u32, x)) }; go(t, xs[params + i], y, ps, got, rest) }
    }
    if let Let(_, v, r) = t.cx.n(b) { let r = t.cx.inst(r, &[v]); return defaults(t, own, r) }
    let (h, xs) = t.cx.spine(b);
    let Const(k, ls) = t.cx.n(h) else { return None };
    let Kind::Ctor { ind, params, fields, .. } = decl(k).kind else { return None };
    if xs.len() != params + fields { return None }
    let whole = find(&format!("{}.ofDefaults", show(ind))).filter(|&g| decl(g).module <= decl(own).module && g != own && matches!(decl(g).kind, Kind::Def(..)) && !reaches(g, own)).and_then(|g| {
        let (ty, v, top) = (t.cx.const_type(g, ls), t.cx.const_value(g, ls)?, t.cx.above(&[b]));
        let mut ty = ty;
        for _ in 0..params { let Pi(_, r) = t.cx.n(ty) else { return None }; ty = r }
        let ty = t.cx.inst(ty, &xs[..params]);
        let ps = t.cx.open_pis(ty, top, usize::MAX).0;
        let p = t.cx.beta(v, &[&xs[..params], &ps[..]].concat());
        let (mut got, mut rest) = (Map::default(), vec![]);
        go(t, p, b, &ps, &mut got, &mut rest);
        let ys: Vec<E> = ps.iter().map(|p| got.get(p).copied()).collect::<Option<_>>()?;
        // most of what is given was written
        if ys.iter().filter(|&&y| { let w = crate::rec::whole(t, y, 200); let h = t.cx.head(w); match t.cx.n(h) { Proj(..) => true, Const(c, _) => decl(c).proj.is_some(), _ => false } }).count() > 2 { return None }
        let mark = t.cx.mark();
        let same = attempt(|| rest.iter().all(|&(p, x)| { let p = t.cx.subst(p, &ps, &ys); t.cx.k.steps = 0; t.soft(p, x) }));
        let trace = t.cx.take(mark);
        let mut items = t.items_of(trace);
        items.retain(|&i| !crate::decl::open_by_mark(crate::level::item_const(i).0));
        let f = t.cx.mk(Const(g, ls));
        (matches!(same, Ok(true)) && t.line(&items).is_empty()).then(|| t.cx.apps(f, &[&xs[..params], &ys[..]].concat()))
    });
    if whole.is_some() { return whole }
    let ys: Vec<Option<E>> = xs[params..].iter().map(|&x| defaults(t, own, x)).collect();
    ys.iter().any(|y| y.is_some()).then(|| { let ys: Vec<E> = ys.iter().zip(&xs[params..]).map(|(y, &x)| y.unwrap_or(x)).collect(); t.cx.apps(h, &[&xs[..params], &ys[..]].concat()) })
}

/// An instance on a sealed synonym that is another carried along wrap and unwrap, as S.along.
pub fn along(t: &mut Tr, own: Name, b: E, r: E) -> Option<E> {
    if let Let(_, v, x) = t.cx.n(b) { let x = t.cx.inst(x, &[v]); return along(t, own, x, r) }
    let class = t.cx.head_const(r)?;
    let g = find(&format!("{}.along", show(class))).filter(|&g| decl(g).module <= decl(own).module && g != own && !reaches(g, own))?;
    if !matches!(decl(t.cx.head_const(b)?).kind, Kind::Ctor { .. }) { return None }
    // the casts, and the instances of the class beneath
    let carrier = t.cx.spine(r).1.iter().filter_map(|&x| t.cx.head_const(x)).find(|&k| find(&format!("{}.wrap", show(k))).is_some());
    let (mut casts, mut firsts, mut todo, mut seen): ([Option<E>; 2], Vec<E>, _, _) = ([None; 2], vec![], vec![b], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) || seen.len() > 30_000 { continue }
        let (h, ys) = t.cx.spine(e);
        if let Const(k, ls) = t.cx.n(h) {
            if show(k).contains("._aux") { if let Some(v) = t.cx.const_value(k, ls) { let n = ys.iter().take_while(|&&y| t.cx.loose(y) == 0).count(); let v = t.cx.beta(v, &ys[..n]); todo.push(v) } }
            let n = env().binders(decl(k).ty).len();
            if let Some(i) = [".wrap", ".unwrap"].iter().position(|s| show(k).ends_with(s)).filter(|&i| env().casts.contains(&k) && ys.len() == n && show(k).strip_suffix([".wrap", ".unwrap"][i]) == carrier.map(show)) { let f = t.cx.apps(h, &ys[..n - 1]); if t.cx.loose(f) == 0 && env().result_head(decl(k).ty).is_some() { casts[i].get_or_insert(f); } }
            if t.cx.loose(e) == 0 && ys.len() == n && env().result_head(decl(k).ty) == Some(class) && !matches!(decl(k).kind, Kind::Ctor { .. }) { firsts.push(e) }
        } else if let Local(_, u, _) = t.cx.n(e) { if t.cx.head_const(u) == Some(class) { firsts.push(e) } } else { t.cx.n(h).map(|x, _| { todo.push(x); x }); }
        todo.extend(ys);
    }
    let why = |w: &str| if logs("fold") { eprintln!("  along {}: {w}", show(own)) };
    let [Some(w), Some(u)] = casts else { if carrier.is_some() { why(&format!("casts {casts:?} in {}", t.cx.show(b, 5))) } return None };
    if firsts.is_empty() { why("no first instance") }
    let d = decl(g);
    let fresh: Vec<Name> = d.levels.iter().map(|&u| u | 1 << 31).collect();
    let ls: Vec<L> = fresh.iter().map(|&u| t.cx.lmk(LN::Param(u))).collect();
    let (ty, bs, top) = (t.cx.import(d.ty, &d.levels, &ls), env().binders(d.ty), t.cx.above(&[b, r]));
    let (ps, res) = t.cx.open_pis(ty, top, usize::MAX);
    let at = bs.iter().position(|x| show(x.0) == "wrap")?;
    for first in firsts {
        let mut m = M { xs: ps.clone(), params: fresh.clone(), ..Default::default() };
        m.go(&mut t.cx, res, r);
        let of = t.cx.quiet(|k| k.infer(first));
        let Some(&i) = ps[at + 4..].iter().rfind(|&&p| t.cx.head_const(t.cx.local_type(p)) == Some(class)) else { return None };
        let want = t.cx.local_type(i);
        if !m.go(&mut t.cx, want, of) { why("its type"); continue }
        m.got.extend([(ps[at], w), (ps[at + 1], u), (i, first)]);
        for &p in &ps[..at] { let (Some(&y), Sort(l)) = (m.got.get(&p), t.cx.n(t.cx.local_type(p))) else { continue }; let s = t.cx.quiet(|k| { let s = k.infer(y); k.whnf(s) }); if let Sort(k) = t.cx.n(s) { m.level(&t.cx, l, k) } }
        let Some(ls) = fresh.iter().map(|u| m.levels.get(u).copied()).collect::<Option<Vec<L>>>() else { why("levels"); continue };
        let ls = t.cx.levels(&ls);
        let (mut rest, mut ys) = (t.cx.const_type(g, ls), vec![]);
        for p in &ps {
            let Pi(a, x) = t.cx.n(rest) else { unreachable!() };
            let a = t.cx.inst(a, &ys);
            rest = x;
            let Some(y) = m.got.get(p).copied().or_else(|| by_rfl(t, a)) else { break };
            if !attempt(|| t.cx.quiet(|k| { let v = k.infer(y); k.defeq(a, v) })).unwrap_or(false) { break }
            ys.push(y);
        }
        if ys.len() < ps.len() { why(show(bs[ys.len()].0)); continue }
        let f = t.cx.mk(Const(g, ls));
        let (e, mark) = (t.cx.apps(f, &ys), t.cx.mark());
        let same = attempt(|| { t.cx.k.steps = 0; t.soft(e, b) });
        let trace = t.cx.take(mark);
        let mut items = t.items_of(trace);
        items.retain(|&i| !crate::decl::open_by_mark(crate::level::item_const(i).0));
        let line = t.line(&items);
        if matches!(same, Ok(true)) && line.is_empty() { return Some(e) }
        why(&format!("{same:?}, line {line:?}"))
    }
    None
}

/// g at the arguments that make its result fit: by the types ts, then by instances of the pool.
fn applied(t: &mut Tr, g: Name, top: u32, first: impl FnOnce(&mut Tr, &mut M, &[E], E) -> bool, pool: &[(E, E)]) -> Option<E> {
    let d = decl(g);
    let fresh: Vec<Name> = d.levels.iter().map(|&u| u | 1 << 31).collect();
    let ls: Vec<L> = fresh.iter().map(|&u| t.cx.lmk(LN::Param(u))).collect();
    let ty = t.cx.import(d.ty, &d.levels, &ls);
    let (ps, res) = t.cx.open_pis(ty, top, usize::MAX);
    let mut m = M { xs: ps.clone(), params: fresh.clone(), ..Default::default() };
    if !first(t, &mut m, &ps, res) { return None }
    for &p in ps.iter().rev() {
        if m.got.contains_key(&p) { continue }
        let want = t.cx.local_type(p);
        let k = t.cx.head_const(want).filter(|&k| decl(k).class)?;
        let &(y, _) = pool.iter().find(|x| t.cx.head_const(x.1) == Some(k) && { let had = (m.got.clone(), m.levels.clone()); m.go(&mut t.cx, want, x.1) || { (m.got, m.levels) = had; false } })?;
        m.got.insert(p, y);
    }
    for &p in &ps { let (Some(&y), Sort(l)) = (m.got.get(&p), t.cx.n(t.cx.local_type(p))) else { continue }; let u = t.cx.quiet(|k| { let u = k.infer(y); k.whnf(u) }); if let Sort(k) = t.cx.n(u) { m.level(&t.cx, l, k) } }
    let ls = fresh.iter().map(|u| m.levels.get(u).copied()).collect::<Option<Vec<L>>>()?;
    let ls = t.cx.levels(&ls);
    let (mut rest, mut ys) = (t.cx.const_type(g, ls), vec![]);
    for p in &ps {
        let Pi(a, x) = t.cx.n(rest) else { unreachable!() };
        let (a, y) = (t.cx.inst(a, &ys), *m.got.get(p)?);
        rest = x;
        let v = t.cx.quiet(|k| k.infer(y));
        if a != v && t.cx.openly(50_000, |k| k.deq(a, v)) != Some(true) { return None }
        ys.push(y)
    }
    let f = t.cx.mk(Const(g, ls));
    Some(t.cx.apps(f, &ys))
}
/// A parent that has laws is an instance that stands.
pub fn shares(t: &mut Tr, b: E) -> bool {
    let (h, ys) = t.cx.spine(b);
    let Some(&Kind::Ctor { params, .. }) = t.cx.head_const(h).map(|k| &decl(k).kind) else { return t.cx.head_const(h).is_some_and(crate::inst::instance) };
    ys[params.min(ys.len())..].iter().any(|&y| { let u = t.cx.quiet(|k| k.infer(y)); !t.cx.is_prop(u) && matches!(t.cx.head_const(u).map(|k| (decl(k).class, &decl(k).kind)), Some((true, Kind::Ind(Ind { fields: Some(fs), .. }))) if fs.len() > 1) && shares(t, y) })
}
/// An open instance takes its parents and laws from the first instance on its carrier that has them, so that two roads to a structure meet with no η for proofs.
pub fn meet(t: &mut Tr, own: Name, xs: &[E], b: E, r: E) -> Option<E> {
    type Index = (Map<Name, Vec<Name>>, Map<Name, Vec<Name>>);
    static ON: std::sync::OnceLock<Index> = std::sync::OnceLock::new();
    if !t.cx.head_const(r).is_some_and(|k| decl(k).class) { return None }
    let sorts = |t: &mut Tr, r: E| -> Vec<E> { let ys = t.cx.spine(r).1; ys.into_iter().filter(|&y| { let u = t.cx.quiet(|k| k.infer(y)); matches!(t.cx.n(u), Sort(_)) }).collect() };
    let ts = sorts(t, r);
    let a = *ts.iter().rev().find(|&&y| t.cx.head_const(y).is_some()).or(ts.last())?;
    let (on, forget) = ON.get_or_init(|| {
        let (mut on, mut forget): Index = Default::default();
        for m in &env().modules { for &c in &m.decls {
            let d = decl(c);
            if !matches!(d.kind, Kind::Def(..) | Kind::Thm(_)) || !crate::inst::instance(c) || show(c).starts_with("Lean.") || show(c).starts_with("Std.") || !env().result_head(d.ty).is_some_and(|k| decl(k).class) { continue }
            let ks = env().constants(d.ty);
            if ks.iter().all(|&k| decl(k).class || crate::inst::instance(k)) { if env().binders(d.ty).last().is_some_and(|x| x.1 == Bi::Inst) {
                let ls = t.own(c).1;
                let (mut ty, mut last) = (t.cx.const_type(c, ls), None);
                while let Pi(a, b) = t.cx.n(ty) { (last, ty) = (t.cx.head_const(a), b) }
                if let Some(k) = last { forget.entry(k).or_default().push(c) }
            } }
            else if d.proj.is_none() { for &k in ks.iter().filter(|&&k| !decl(k).class && !crate::inst::instance(k)) { on.entry(k).or_default().push(c) } }
        } }
        (on, forget)
    });
    let here = decl(own).module;
    let (mut seen, mut todo) = (Set::default(), vec![here]);
    while let Some(m) = todo.pop() { if seen.insert(m) { todo.extend(&env().modules[m as usize].imports) } }
    let at = |c: Name| env().modules[here as usize].decls.iter().position(|&x| x == c);
    let before = |c: Name| seen.contains(&decl(c).module) && (decl(c).module != here || at(c) < at(own) && decl(c).range.map(|r| r.0) <= decl(own).range.map(|r| r.0));
    /// The names of the laws and of the parents that are propositions.
    fn has(k: Name) -> &'static Set<Name> {
        static HAS: std::sync::LazyLock<std::sync::RwLock<Map<Name, &'static Set<Name>>>> = std::sync::LazyLock::new(Default::default);
        if let Some(r) = HAS.read().unwrap().get(&k) { return r }
        let mut r: Set<Name> = Set::default();
        r.insert(k);
        if let Kind::Ind(Ind { fields: Some(fs), .. }) = &decl(k).kind { for (i, &f) in fs.iter().enumerate() {
            let Some(p) = crate::inst::projection(k, i as u32) else { continue };
            match env().result_head(decl(p).ty).filter(|&c| decl(c).class && c != k && env().binders(decl(p).ty).len() == decl(p).proj.unwrap().params + 1) { Some(c) => r.extend(has(c)), None => if matches!(decl(p).kind, Kind::Thm(_)) { r.insert(f); } }
        } }
        let r: &'static Set<Name> = Box::leak(Box::new(r));
        HAS.write().unwrap().insert(k, r);
        r
    }
    let mine = has(t.cx.head_const(r)?);
    let lawful = |k: &Name| !env().decls[*k as usize].as_ref().is_some_and(|d| d.class && has(*k).len() == 1);
    let cands: Vec<Name> = t.cx.head_const(a).and_then(|k| on.get(&k)).map_or(&[][..], |v| v).iter().copied().filter(|&c| has(env().result_head(decl(c).ty).unwrap()).iter().any(|k| mine.contains(k) && lawful(k)) && before(c)).take(400).collect();
    let bare = ts.iter().all(|&y| matches!(t.cx.n(y), Local(..)));
    if cands.is_empty() && !bare { return None }
    let top = t.cx.above(&[b, r]) + xs.len() as u32;
    // the instances at hand: the binders, what they forget to, and those that the value names
    let mut pool: Vec<(E, E)> = xs.iter().map(|&x| (x, t.cx.local_type(x))).filter(|x| t.cx.head_const(x.1).is_some_and(|k| decl(k).class)).collect();
    let close = |t: &mut Tr, pool: &mut Vec<(E, E)>| { let mut i = 0; while i < pool.len() && pool.len() < 300 {
        let (x, u) = pool[i];
        i += 1;
        for &g in forget.get(&t.cx.head_const(u).unwrap()).map_or(&[][..], |v| v).iter().filter(|&&g| before(g)) {
            let Some(y) = applied(t, g, top, |t, m, ps, _| { let p = *ps.last().unwrap(); let w = t.cx.local_type(p); t.cx.head_const(w) == t.cx.head_const(u) && m.go(&mut t.cx, w, u) && { m.got.insert(p, x); true } }, &[]) else { continue };
            let v = t.cx.quiet(|k| k.infer(y));
            let n = t.cx.spine(v).1.iter().take_while(|&&z| { let z = t.cx.quiet(|k| k.infer(z)); matches!(t.cx.n(z), Sort(_)) }).count();
            if !pool.iter().any(|p| t.cx.head_const(p.1) == t.cx.head_const(v) && t.cx.spine(p.1).1[..n] == t.cx.spine(v).1[..n]) { pool.push((y, v)) }
        }
    } };
    close(t, &mut pool);
    let roads = pool.len();
    let (mut todo, mut met) = (vec![b, r], Set::default());
    while let Some(e) = todo.pop() {
        if !met.insert(e) || met.len() > 5000 { continue }
        let (h, ys) = t.cx.spine(e);
        if let Const(g, _) = t.cx.n(h) { if t.cx.loose(e) == 0 && crate::inst::instance(g) && ys.len() == env().binders(decl(g).ty).len() { let u = t.cx.quiet(|k| k.infer(e)); if t.cx.head_const(u).is_some_and(|k| decl(k).class) { pool.push((e, u)) } } } else { t.cx.n(h).map(|x, _| { todo.push(x); x }); }
        todo.extend(ys)
    }
    // what they have: structures by class, laws by name
    let (mut wholes, mut laws): (Map<Name, Vec<E>>, Map<Name, Vec<E>>) = Default::default();
    let mut have: Vec<(E, E)> = cands.into_iter().filter_map(|c| { let j = applied(t, c, top, |t, m, _, res| { let us = sorts(t, res); if us.len() == ts.len() { us.iter().zip(&ts).all(|(&p, &y)| m.go(&mut t.cx, p, y)) } else { us.len() == 1 && t.cx.head_const(us[0]) == t.cx.head_const(a) && m.go(&mut t.cx, us[0], a) } }, &pool)?; Some((j, t.cx.quiet(|k| k.infer(j)))) }).collect();
    if bare { for &x in &pool[..roads] { if sorts(t, x.1).iter().all(|y| ts.contains(y)) { have.push(x) } } } else { close(t, &mut have) }
    for (j, u) in have {
        if !has(t.cx.head_const(u)?).iter().any(|k| mine.contains(k) && lawful(k)) { continue }
        let mut todo = vec![j];
        while let Some(x) = todo.pop() {
            let u = t.cx.quiet(|k| k.infer(x));
            let Some(k) = t.cx.head_const(u).filter(|&k| decl(k).class) else { continue };
            wholes.entry(k).or_default().push(x);
            let Kind::Ind(Ind { fields: Some(fs), .. }) = &decl(k).kind else { continue };
            if t.cx.is_prop(u) { continue }
            for (i, &f) in fs.iter().enumerate().rev() { let y = t.cx.mk(Proj(k, i as u32, x)); let v = t.cx.quiet(|k| k.infer(y)); if t.cx.head_const(v).is_some_and(|k| decl(k).class) { todo.push(y) } else if t.cx.is_prop(v) { laws.entry(f).or_default().push(y) } }
        }
    }
    if logs("fold") { eprintln!("  meet {}: {} classes, laws {:?}", show(own), wholes.len(), laws.iter().map(|x| format!("{} {}", show(*x.0), x.1.len())).collect::<Vec<_>>()) }
    if wholes.is_empty() { return None }
    /// A law of a hypothesis, along some road.
    fn given(t: &mut Tr, y: E) -> bool {
        let mut e = crate::rec::whole(t, y, 200);
        loop { let (h, ys) = t.cx.spine(e); match t.cx.n(h) { Proj(_, _, x) if ys.is_empty() => e = x, Const(c, _) if !ys.is_empty() && (decl(c).proj.is_some_and(|p| ys.len() == p.params + 1) || crate::inst::instance(c)) => e = *ys.last().unwrap(), Local(..) => return ys.is_empty(), _ => return false } }
    }
    fn go(t: &mut Tr, e: E, u: E, top: bool, wholes: &Map<Name, Vec<E>>, laws: &Map<Name, Vec<E>>) -> E {
        if let Let(_, v, r) = t.cx.n(e) { let r = t.cx.inst(r, &[v]); let x = go(t, r, u, top, wholes, laws); return if x == r { e } else { x } }
        let (Const(k, ls), ps) = ({ let h = t.cx.head(u); t.cx.n(h) }, t.cx.spine(u).1) else { return e };
        let Kind::Ind(Ind { fields: Some(fs), ctors, params, .. }) = &decl(k).kind else { return e };
        let prop = t.cx.is_prop(u);
        // an instance, or a part of one, has met already
        let mut base = e;
        loop { let (h, ys) = t.cx.spine(base); match t.cx.n(h) { Proj(_, _, x) if ys.is_empty() => base = x, Const(c, _) if decl(c).proj.is_some_and(|p| ys.len() == p.params + 1) => base = *ys.last().unwrap(), _ => break } }
        if !prop && t.cx.head_const(base).map_or(true, crate::inst::instance) { return e }
        if !top { for &j in wholes.get(&k).map_or(&[][..], |v| v) { let v = t.cx.quiet(|k| k.infer(j)); if t.cx.openly(100_000, |c| c.deq(v, u) && (prop || c.deq(j, e))) == Some(true) { return if prop || fs.len() > 1 { j } else { e } } } }
        if prop || ps.len() != *params { return e }
        let (h, ys) = t.cx.spine(e);
        let made = t.cx.head_const(h) == Some(ctors[0]) && ys.len() == params + fs.len();
        let (mut ty, mut zs, mut moved) = (t.cx.const_type(ctors[0], ls), ps.clone(), false);
        for _ in 0..*params { let Pi(_, r) = t.cx.n(ty) else { return e }; ty = r }
        for (i, f) in fs.iter().enumerate() {
            let Pi(d, r) = t.cx.n(ty) else { return e };
            let (d, y) = (t.cx.inst(d, &zs), if made { ys[params + i] } else { t.cx.mk(Proj(k, i as u32, e)) });
            ty = r;
            let z = if t.cx.head_const(d).is_some_and(|k| decl(k).class) { go(t, y, d, false, wholes, laws) } else if t.cx.is_prop(d) && !given(t, y) {
                laws.get(f).and_then(|v| v.iter().copied().find(|&j| { let v = t.cx.quiet(|k| k.infer(j)); t.cx.openly(100_000, |c| c.deq(v, d)) == Some(true) })).unwrap_or(y) } else { y };
            moved |= z != y;
            zs.push(z)
        }
        if moved { let c = t.cx.mk(Const(ctors[0], ls)); t.cx.apps(c, &zs) } else { e }
    }
    let x = go(t, b, r, true, &wholes, &laws);
    (x != b).then_some(x)
}
