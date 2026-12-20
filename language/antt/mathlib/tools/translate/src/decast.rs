// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lean computes a cast along any proof of `a = a` (its rule K), and antt only between equal closed values. This file rewrites bodies so that
//! they compute without that: it drops a cast whose two ends convert, makes a case analysis through equations on an indexed family direct,
//! and folds the body of Quot.rec. Applied to constructors, a new body computes as the old one does.
//! The kernel calls this when it first reads a constant's type or value.
use crate::env::*;
use crate::kernel::*;
use crate::term::N::*;
use crate::term::*;
use crate::util::*;
use std::sync::OnceLock;

/// The places of the two ends and of the term that is cast, and the number of arguments.
const CASTS: [(&str, usize, usize, usize, usize); 7] = [("Eq.rec", 1, 4, 3, 6), ("Eq.ndrec", 1, 4, 3, 6), ("Eq.recOn", 1, 3, 5, 6), ("Eq.casesOn", 1, 3, 5, 6),
    ("cast", 0, 1, 3, 4), ("Eq.mp", 0, 1, 3, 4), ("Eq.mpr", 0, 1, 3, 4)];
/// These stay as they are, because a proof in Mathlib repeats their bodies.
const KEEP: [&str; 2] = ["SimpleGraph.Walk.drop.match_1", "SimpleGraph.ConnectedComponent.walk_toSimpleGraph._unary"];
static CHANGED: std::sync::Mutex<Vec<(Name, &str)>> = std::sync::Mutex::new(vec![]);
pub fn note(c: Name, what: &'static str) { CHANGED.lock().unwrap().push((c, what)) }
/// The declarations changed so far, a line each: name, module, what.
pub fn changed() -> String {
    let mut v = CHANGED.lock().unwrap().clone();
    v.sort(); v.dedup();
    v.iter().map(|&(c, what)| format!("{}\t{}\t{what}\n", show(c), env().modules[decl(c).module as usize].name)).collect()
}
fn casts() -> &'static Map<Name, (usize, usize, usize, usize)> {
    static C: OnceLock<Map<Name, (usize, usize, usize, usize)>> = OnceLock::new();
    C.get_or_init(|| CASTS.iter().filter_map(|&(s, a, b, x, n)| Some((find(s)?, (a, b, x, n)))).collect())
}
/// The state of one walk over a term.
#[derive(Default)]
struct Walk {
    has_cast: Map<E, bool>, done: Map<E, E>,
    /// The locals in scope.
    ctx: Vec<E>,
    /// Whether case analyses may be rewritten, and whether one was.
    cases: bool, did_cases: bool,
}
/// An index, or the major premise, at a case analysis: a variable, or a constructor on variables (with its type, levels, parameters and fields).
enum Index { Var, Ctor(Name, Name, Ls, Vec<E>, Vec<E>) }
/// A case analysis that direct_cases rewrites.
struct Cases {
    /// The indices and the major premise: their forms, the terms, and locals for the motive's binders.
    forms: Vec<Index>, args: Vec<E>, own: Vec<E>,
    /// The type of the major premise, as a function of the indices.
    family: E,
    goal: E,
    /// The locals that move into the motive, because their types name the variables that are taken apart.
    used: Vec<E>,
    /// The new motive's universe level.
    level: L,
    old_motive: E, motive: E,
}
fn is_no_confusion(c: Name) -> bool { decl(c).no_confusion || show(c).ends_with(".noConfusion") }

impl Cx {
    /// v is the value of the definition c of type ty, or, with no ty, the statement of the theorem c. raw is v in the dump.
    pub(crate) fn decast(&mut self, c: Name, ls: Ls, ty: Option<E>, raw: Raw, v: E) -> E {
        if !env().names_any(raw, |k| casts().contains_key(&k)) || casts().contains_key(&c) || is_no_confusion(c) || KEEP.iter().any(|k| show(c).ends_with(k)) { return v }
        let k = &mut self.k;
        let old = (k.trail.len(), std::mem::take(&mut k.eager), std::mem::take(&mut k.mode), std::mem::take(&mut k.minimize));
        let mut r = v;
        for cases in [true, false] {
            let mut st = Walk { cases, ..Walk::default() };
            let w = self.decast_term(v, &mut st);
            if w == v || ty.is_none() && !st.did_cases { break }
            // A statement changes only if the proof fails the check against it, as it does where the statement repeats a changed body.
            if let (None, Kind::Thm(p)) = (ty, &decl(c).kind) {
                let l = self.ls(ls);
                let p = self.import(*p, &decl(c).levels, &l);
                if attempt(|| self.check_against(p, v)).is_err() { r = w; CHANGED.lock().unwrap().push((c, "statement")) }
                break;
            }
            // The new body may fail the check, because the proofs inside it may speak of the old one.
            let ok = attempt(|| { self.check_against(w, ty.unwrap()); let t = self.take(old.0); !self.is_hard(t) });
            self.k.mode = 0; self.k.eager = false;
            match ok {
                Ok(true) => { r = w; CHANGED.lock().unwrap().push((c, if st.did_cases { "body: case analysis" } else { "body: idle cast" })); break }
                Err(f) if f.kind == "steps" => std::panic::resume_unwind(Box::new(f)),
                _ => {}
            }
        }
        let k = &mut self.k;
        k.trail.truncate(old.0);
        (k.eager, k.mode, k.minimize) = (old.1, old.2, old.3);
        r
    }
    /// e with Quot.rec, which the base makes primitive, where e has Lean's body of it written out.
    pub(crate) fn refold(&mut self, c: Name, raw: Raw, e: E, what: &'static str) -> E {
        static NAMES: OnceLock<Option<(Name, Name)>> = OnceLock::new();
        let Some((coherent, indep)) = *NAMES.get_or_init(|| find("Quot.indepCoherent").zip(find("Quot.indep"))) else { return e };
        if !env().names_any(raw, |k| k == indep) || show(c).starts_with("Quot.") { return e }
        fn go(c: &mut Cx, e: E, coherent: Name, seen: &mut Map<E, E>) -> E {
            if let Some(&r) = seen.get(&e) { return r }
            let n = c.n(e).map(|x, _| go(c, x, coherent, seen));
            let mut r = c.remk(e, n);
            let (_, xs) = c.spine(r);
            if xs.len() == 6 && c.is(r, "Eq.rec") && c.is(xs[1], "PSigma.fst") && c.is(xs[3], "PSigma.snd") {
                let (l, l2) = (*c.spine(xs[1]).1.last().unwrap(), *c.spine(xs[3]).1.last().unwrap());
                let mut ys = c.spine(l).1;
                // Lean may have moved the proof into a theorem of its own.
                if let Some(p) = ys.get_mut(4).filter(|p| c.head_const(**p).is_some_and(|k| k != coherent && matches!(decl(k).kind, Kind::Thm(_)))) {
                    let (h, zs) = c.spine(*p);
                    let Const(k, ls) = c.n(h) else { unreachable!() };
                    let v = c.const_value(k, ls).unwrap();
                    *p = c.beta(v, &zs)
                }
                if l == l2 && ys.len() == 6 && c.is(l, "Quot.lift") && ys[5] == xs[4] && c.head_const(ys[4]) == Some(coherent) {
                    let (h, mut zs) = c.spine(ys[4]);
                    let (Const(_, ls), rec) = (c.n(h), named("Quot.rec")) else { unreachable!() };
                    let ls: Vec<L> = decl(rec).levels.iter().map(|u| c.lss[ls as usize][decl(coherent).levels.iter().position(|v| v == u).unwrap()]).collect();
                    zs.push(xs[4]);
                    if zs.len() == 6 { r = c.call("Quot.rec", &ls, &zs) }
                }
            }
            seen.insert(e, r);
            r
        }
        let r = go(self, e, coherent, &mut Map::default());
        if r != e { CHANGED.lock().unwrap().push((c, what)) }
        r
    }
    fn has_cast(&self, e: E, st: &mut Walk) -> bool {
        match self.n(e) {
            Const(c, _) => casts().contains_key(&c) || is_no_confusion(c),
            App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..) => {
                if let Some(&r) = st.has_cast.get(&e) { return r }
                let mut r = false;
                self.n(e).map(|x, _| { r = r || self.has_cast(x, st); x });
                st.has_cast.insert(e, r);
                r
            }
            _ => false,
        }
    }
    fn next_level(&self, st: &Walk) -> u32 { st.ctx.last().map_or(0, |&x| self.level(x)) + 1 }
    fn decast_term(&mut self, e: E, st: &mut Walk) -> E {
        if !self.has_cast(e, st) { return e }
        if let Some(&r) = st.done.get(&e) { return r }
        let r = if self.is_proof(e) { e } else {
            match self.n(e) {
                Lam(a, b) | Pi(a, b) | Let(a, _, b) => {
                    let (a, level) = (self.decast_term(a, st), self.next_level(st));
                    let v = if let Let(_, v, _) = self.n(e) { self.decast_term(v, st) } else { 0 };
                    let x = if let Let(..) = self.n(e) { self.let_local(level, a, v, 0) } else { self.local(level, a, 0) };
                    let b = self.kinst(b, &[x]);
                    st.ctx.push(x);
                    let b = self.decast_term(b, st);
                    st.ctx.pop();
                    let b = self.abstr(b, &[x]);
                    self.remk(e, match self.n(e) { Lam(..) => Lam(a, b), Pi(..) => Pi(a, b), _ => Let(a, v, b) })
                }
                Proj(s, i, x) => { let x = self.decast_term(x, st); self.mk(Proj(s, i, x)) }
                App(..) => {
                    let (h, xs) = self.spine(e);
                    if let Some(r) = self.drop_idle(h, &xs).or_else(|| self.direct_cases(h, &xs, st)) { self.decast_term(r, st) } else {
                        let h = self.decast_term(h, st);
                        let xs: Vec<E> = xs.iter().map(|&x| self.decast_term(x, st)).collect();
                        self.apps(h, &xs)
                    }
                }
                _ => e,
            }
        };
        st.done.insert(e, r);
        r
    }
    /// What h at xs reduces to, if h is a cast whose ends convert by soft steps, or a noConfusion that computes.
    fn drop_idle(&mut self, h: E, xs: &[E]) -> Option<E> {
        let Const(c, _) = self.n(h) else { return None };
        if is_no_confusion(c) {
            let mut e = self.apps(h, xs);
            loop {
                e = self.whc(e, false);
                let h = self.head(e);
                let Const(d, _) = self.n(h) else { return Some(e) };
                if ci(d).kind == CK::Rec { return None }
                if !(ci(d).kind == CK::Def && (is_no_confusion(d) || decl(d).aux_rec || casts().contains_key(&d))) { return Some(e) }
                e = self.unfold(e, h)
            }
        }
        let &(a, b, x, n) = casts().get(&c)?;
        (xs.len() >= n && self.bounded(100_000, |c| c.in_mode(SOFT, |c| c.deq(xs[a], xs[b]))) == Some(true)).then(|| self.kbeta(xs[x], &xs[n..]))
    }
    fn mentions(&mut self, e: E, xs: &[E]) -> bool { let mut s = xs.to_vec(); s.sort_by_key(|&x| self.level(x)); self.abstr(e, &s) != e }
    /// e with ys for the locals xs, in any order.
    fn replace(&mut self, e: E, xs: &[E], ys: &[E]) -> E {
        let mut p: Vec<(E, E)> = xs.iter().copied().zip(ys.iter().copied()).collect();
        p.sort_by_key(|p| self.level(p.0));
        let (xs, ys): (Vec<E>, Vec<E>) = p.into_iter().unzip();
        self.subst(e, &xs, &ys)
    }
    /// Copies of the locals ds from this level on, with ys for xs in their types; both lists grow.
    fn copies(&mut self, ds: &[E], xs: &mut Vec<E>, ys: &mut Vec<E>, level: u32) -> Vec<E> {
        ds.iter().enumerate().map(|(k, &d)| {
            let t = self.local_type(d);
            let t = self.replace(t, xs, ys);
            let y = self.local(level + k as u32, t, 0);
            xs.push(d); ys.push(y);
            y
        }).collect()
    }
    /// Turns `I.casesOn (fun is' x' => is = is' → x ≍ x' → G) is x minors rfl rfl` into `I.casesOn (fun is x => ∀ ys, G) is x minors' ys`,
    /// where x is a variable and ys are the locals that depend on is or x. Where an index is a constructor on variables,
    /// the new motive takes that index apart, and is PUnit in the other cases.
    fn direct_cases(&mut self, h: E, xs: &[E], st: &mut Walk) -> Option<E> {
        let Const(c, ls) = self.n(h) else { return None };
        if !st.cases || !decl(c).aux_rec { return None }
        let i = find(show(c).strip_suffix(".casesOn")?)?;
        let Kind::Ind(ind) = &decl(i).kind else { return None };
        let (p, n, k) = (ind.params, ind.indices + 1, ind.ctors.len());
        if n == 1 || xs.len() < p + 1 + 2 * n + k || decl(c).levels.len() == decl(i).levels.len() { return None }
        let (args, minors, base) = (&xs[p + 1..p + 1 + n], &xs[p + 1 + n..p + 1 + n + k], self.next_level(st));
        let (mut forms, mut vars) = (vec![], vec![]);
        for &a in args {
            if let Local(..) = self.n(a) { forms.push(Index::Var); vars.push(a); continue }
            let (c, ls, ps, zs) = self.as_ctor(a)?;
            let Kind::Ctor { ind: j, .. } = decl(c).kind else { return None };
            let Kind::Ind(Ind { indices: 0, .. }) = &decl(j).kind else { return None };
            vars.extend(&zs);
            forms.push(Index::Ctor(c, j, ls, ps, zs))
        }
        let vars = &vars[..];
        if !matches!(forms[n - 1], Index::Var) || !(0..vars.len()).all(|j| matches!(self.n(vars[j]), Local(..)) && !vars[..j].contains(&vars[j])) { return None }
        if xs[..p].iter().any(|&x| self.mentions(x, vars)) { return None }
        let plain = forms.iter().all(|x| matches!(x, Index::Var));
        let (mut own, mut b) = (vec![], xs[p]);
        for j in 0..n {
            let Lam(a, r) = self.n(b) else { return None };
            let a = self.kinst(a, &own);
            if self.mentions(a, vars) || !plain && j + 1 < n && self.level(a) >= base { return None }
            own.push(self.local(base + j as u32, a, 0));
            b = r
        }
        let b = self.kinst(b, &own);
        let (eqs, goal) = self.open_pis(b, base + n as u32, n);
        if eqs.len() != n || self.level(goal) >= base { return None }
        for j in 0..n {
            let t = self.local_type(eqs[j]);
            let (_, a) = self.spine(t);
            if !(self.is(t, "Eq") && a.len() == 3 || self.is(t, "HEq") && a.len() == 4) || !(0..n).any(|i| a[1] == args[i] && a[a.len() - 1] == own[i]) { return None }
        }
        // The locals whose types depend on the variables that are taken apart, and then those of them that are used.
        let (mut dependent, mut all) = (vec![], vars.to_vec());
        for y in st.ctx.clone() {
            if vars.contains(&y) { continue }
            let t = self.local_type(y);
            if let LetLocal(_, _, v) = self.n(y) { let v = self.lets[v as usize].0; if self.mentions(v, &all) || self.mentions(t, &all) { return None } }
            if self.mentions(t, &all) { dependent.push(y); all.push(y) }
        }
        for &x in vars { let t = self.local_type(x); if self.mentions(t, &dependent) { return None } }
        let (mut used, mut users) = (vec![], minors.to_vec());
        users.push(goal);
        for &y in dependent.iter().rev() { if users.clone().iter().any(|&u| self.mentions(u, &[y])) { used.insert(0, y); users.push(self.local_type(y)) } }
        let g = self.bind(Pi, &used, goal);
        let mut levels = self.ls(ls);
        levels[0] = self.sort_of(g);
        let family = self.local_type(own[n - 1]);
        let family = self.bind(Lam, &own[..n - 1], family);
        let mut cs = Cases { forms, args: args.to_vec(), own: own.clone(), family, goal, used: used.clone(), level: levels[0], old_motive: xs[p], motive: 0 };
        let g = self.new_motive(&cs, &[], &[], &[], base + n as u32)?;
        let g = self.kbeta(g, &own[n - 1..]);
        let motive = self.bind(Lam, &own, g);
        cs.motive = motive;
        // The types of the minor premises are read with a local for the motive, so that they show its arguments.
        let mut t = self.const_type(c, ls);
        let mut ys = xs[..p].to_vec();
        for _ in 0..p { let Pi(_, r) = self.n(t) else { return None }; t = r }
        let Pi(a, r) = self.n(t) else { return None };
        let a = self.kinst(a, &ys);
        ys.push(self.local(base, a, 0));
        t = r;
        for &x in args { let Pi(_, r) = self.n(t) else { return None }; t = r; ys.push(x) }
        let mut out = xs[..p].to_vec();
        out.push(motive);
        out.extend(args);
        for &minor in minors {
            let Pi(a, r) = self.n(t) else { return None };
            let a = self.kinst(a, &ys);
            let (fields, at) = self.open_pis(a, base + 1, usize::MAX);
            let (_, at) = self.spine(at);
            let b = self.kbeta(minor, &fields);
            let b = self.new_minor(&cs, &fields, &at, b, base + 1 + fields.len() as u32)?;
            out.push(self.bind(Lam, &fields, b));
            ys.push(minor);
            t = r
        }
        out.extend(&used);
        out.extend(&xs[p + 1 + 2 * n + k..]);
        let h = self.konst(c, &levels);
        st.did_cases = true;
        Some(self.apps(h, &out))
    }
    /// The constructor, levels, parameters and fields of what e reduces to.
    fn as_ctor(&mut self, e: E) -> Option<(Name, Ls, Vec<E>, Vec<E>)> {
        let w = self.whnf(e);
        if let Nat(i) = self.n(w) {
            let none = self.levels(&[]);
            return Some(match self.nats[i as usize].pred() { None => (known().zero, none, vec![], vec![]), Some(q) => (known().succ, none, vec![], vec![self.nat(q)]) });
        }
        let (h, xs) = self.spine(w);
        let Const(c, ls) = self.n(h) else { return None };
        let Kind::Ctor { params, fields, .. } = decl(c).kind else { return None };
        (xs.len() == params + fields).then(|| (c, ls, xs[..params].to_vec(), xs[params..].iter().map(|&z| { let w = self.whnf(z); if let Local(..) = self.n(w) { w } else { z } }).collect()))
    }
    /// J.casesOn on x into the motive m, with a branch made for each constructor from its fields and its application.
    fn cases_on(&mut self, (j, ls, ps): (Name, Ls, &[E]), m: E, x: E, level: u32, mut f: impl FnMut(&mut Cx, Name, &[E], E, u32) -> Option<E>) -> Option<E> {
        let result = self.kbeta(m, &[x]);
        let mut levels = vec![self.sort_of(result)];
        levels.extend(self.ls(ls));
        let mut out = ps.to_vec();
        out.extend([m, x]);
        for &c in &ind(j).ctors {
            let mut t = self.const_type(c, ls);
            for _ in ps { let Pi(_, r) = self.n(t) else { return None }; t = r }
            let t = self.kinst(t, ps);
            let (ws, _) = self.open_pis(t, level, usize::MAX);
            let h = self.mk(Const(c, ls));
            let v = self.apps(h, ps);
            let v = self.apps(v, &ws);
            let b = f(self, c, &ws, v, level + ws.len() as u32)?;
            out.push(self.bind(Lam, &ws, b))
        }
        let h = self.konst(find(&format!("{}.casesOn", show(j)))?, &levels);
        Some(self.apps(h, &out))
    }
    /// The new goal as a function of the major premise, where the first indices are vals, with the terms `to` for the locals `from`.
    fn new_motive(&mut self, cs: &Cases, vals: &[E], from: &[E], to: &[E], level: u32) -> Option<E> {
        let (j, n) = (vals.len(), cs.own.len());
        let with = |xs: &[E], ys: &[E]| [xs, ys].concat();
        let over = |c: &mut Cx, v: &[E], make: fn(E, E) -> N, b: E| { let t = c.kbeta(cs.family, &with(&with(vals, v), &cs.own[j + v.len()..n - 1])); c.mk(make(t, b)) };
        if j == n - 1 {
            let t = self.kbeta(cs.family, vals);
            let x = self.local(level, t, 0);
            let (mut from, mut to) = (with(from, &cs.args[j..]), with(to, &[x]));
            let ds = self.copies(&cs.used, &mut from, &mut to, level + 1);
            let g = self.replace(cs.goal, &from, &to);
            let g = self.bind(Pi, &ds, g);
            return Some(self.bind(Lam, &[x], g));
        }
        let Index::Ctor(c, ty, ls, ps, zs) = &cs.forms[j] else { return self.new_motive(cs, &with(vals, &cs.own[j..=j]), &with(from, &cs.args[j..=j]), &with(to, &cs.own[j..=j]), level) };
        let s = self.mk(Sort(cs.level));
        let m = over(self, &[cs.own[j]], Pi, s);
        let m = self.bind(Lam, &cs.own[j..=j], m);
        self.cases_on((*ty, *ls, ps), m, cs.own[j], level, |cx, d, ws, v, level| if d == *c { cx.new_motive(cs, &with(vals, &[v]), &with(from, zs), &with(to, ws), level) } else {
            let unit = cx.call("PUnit", &[cs.level], &[]);
            Some(over(cx, &[v], Lam, unit))
        })
    }
    /// The new minor premise from the old one b, at the fields of its constructor. `at` has the constructor's indices and its application.
    fn new_minor(&mut self, cs: &Cases, fields: &[E], at: &[E], b: E, level: u32) -> Option<E> {
        let (mut from, mut to, n) = (vec![], vec![], at.len());
        for j in 0..n {
            let Index::Ctor(c, ty, ls, ps, zs) = &cs.forms[j] else { from.push(cs.args[j]); to.push(at[j]); continue };
            match self.as_ctor(at[j]) {
                Some((d, _, _, ws)) if d == *c => { from.extend(zs); to.extend(ws) }
                Some(_) => return Some(self.call("PUnit.unit", &[cs.level], &[])),
                None => {
                    let f = self.whnf(at[j]);
                    if !fields.contains(&f) { return None }
                    for &g in fields { let t = self.local_type(g); if self.mentions(t, &[f]) { return None } }
                    let m = self.kbeta(cs.motive, at);
                    let m = self.bind(Lam, &[f], m);
                    return self.cases_on((*ty, *ls, ps), m, f, level, |cx, _, ws, v, level| {
                        let at: Vec<E> = at.iter().map(|&a| cx.subst(a, &[f], &[v])).collect();
                        let b = cx.subst(b, &[f], &[v]);
                        cx.new_minor(cs, &[fields, ws].concat(), &at, b, level)
                    });
                }
            }
        }
        let ds = self.copies(&cs.used, &mut from, &mut to, level);
        let e = self.kbeta(cs.old_motive, at);
        let (b, mut e, mut refls) = (self.replace(b, &from, &to), self.replace(e, &from, &to), vec![]);
        for _ in 0..n {
            let Pi(d, r) = self.n(e) else { return None };
            let (q, a) = self.spine(d);
            let Const(_, l) = self.n(q) else { return None };
            let l = self.ls(l);
            let refl = self.call(if a.len() == 3 { "Eq.refl" } else { "HEq.refl" }, &l, &a[..2]);
            refls.push(refl);
            e = self.kinst(r, &[refl])
        }
        let b = self.kbeta(b, &refls);
        Some(self.bind(Lam, &ds, b))
    }
}
