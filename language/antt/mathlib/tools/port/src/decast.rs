// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Takes casts out of the bodies of definitions, where Lean's K makes them idle: a cast whose two ends convert, and a case analysis
//! on a variable of an indexed family, at indices that are variables or constructors on variables, through equations. The new body converts with the old at constructors.
use crate::env::*;
use crate::kernel::*;
use crate::term::N::*;
use crate::term::*;
use crate::util::*;
use std::sync::OnceLock;

/// The places of the two ends and of what is cast, and the number of arguments.
const CASTS: [(&str, usize, usize, usize, usize); 7] = [("Eq.rec", 1, 4, 3, 6), ("Eq.ndrec", 1, 4, 3, 6), ("Eq.recOn", 1, 3, 5, 6), ("Eq.casesOn", 1, 3, 5, 6),
    ("cast", 0, 1, 3, 4), ("Eq.mp", 0, 1, 3, 4), ("Eq.mpr", 0, 1, 3, 4)];
/// A proof of Mathlib's repeats the body of this.
const KEEP: &str = "SimpleGraph.ConnectedComponent.walk_toSimpleGraph._unary";
static CHANGED: std::sync::Mutex<Vec<(Name, &str)>> = std::sync::Mutex::new(vec![]);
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
#[derive(Default)]
struct St { has: Map<E, bool>, done: Map<E, E>, ctx: Vec<E>, cases: bool, fired: bool, /// prune.rs: in a proof, with the names of the variables
    proofs: bool, names: Map<E, Name> }
/// An index of the family at a case analysis: a variable, or a constructor (of this type, at these levels and parameters) on variables.
#[derive(Clone)]
enum Ix { Var(E), Con(Name, Name, Ls, Vec<E>, Vec<Ix>) }
/// Terms that give way to variables, and where these begin.
struct Gen { from: Vec<E>, to: Vec<E>, base: u32, done: Map<E, E> }
struct Cases { ixs: Vec<Ix>, own: Vec<E>, fam: E, goal: E, used: Vec<E>, level: L, old: E, motive: E }
fn ctors(j: Name) -> &'static [Name] { if let Kind::Ind(i) = &decl(j).kind { &i.ctors } else { unreachable!() } }
/// names_any on the type or the value of c, asked once for each of two tests.
fn names(c: Name, raw: Raw, which: u8, test: impl Fn(Name) -> bool) -> bool {
    use std::sync::atomic::{AtomicU8, Ordering::Relaxed};
    static KNOWN: std::sync::LazyLock<Vec<AtomicU8>> = std::sync::LazyLock::new(|| env().names.iter().map(|_| AtomicU8::new(0)).collect());
    if raw != decl(c).ty && !matches!(decl(c).kind, Kind::Def(v, _) | Kind::Thm(v) | Kind::Opaque(v) if v == raw) { return env().names_any(raw, test) }
    let (at, x) = (4 * which + 2 * (raw == decl(c).ty) as u8, &KNOWN[c as usize]);
    if x.load(Relaxed) >> at & 1 == 0 { x.fetch_or((1 | (env().names_any(raw, test) as u8) << 1) << at, Relaxed); }
    x.load(Relaxed) >> at & 2 != 0
}
fn confusion(c: Name) -> bool { decl(c).no_confusion || show(c).ends_with(".noConfusion") }

impl Cx {
    /// v is the value of the definition c, or with no ty the type of a theorem, which changes only if it repeats a changed body.
    pub(crate) fn decast(&mut self, c: Name, ls: Ls, ty: Option<E>, raw: Raw, v: E) -> E {
        if !names(c, raw, 0, |k| casts().contains_key(&k)) || casts().contains_key(&c) || confusion(c) || show(c).ends_with(KEEP) { return v }
        let k = &mut self.k;
        let old = (k.trail.len(), std::mem::take(&mut k.eager), std::mem::take(&mut k.mode), k.proofs, std::mem::take(&mut k.minimize));
        let mut r = v;
        for cases in [true, false] {
            let mut st = St { cases, ..St::default() };
            let w = self.dc(v, &mut st);
            if w == v || ty.is_none() && !st.fired { break }
            // the proofs inside may speak of the old body
            if let (None, Kind::Thm(p)) = (ty, &decl(c).kind) {
                let l = self.ls(ls);
                let p = self.import(*p, &decl(c).levels, &l);
                if attempt(|| self.check_against(p, v)).is_err() { r = w; CHANGED.lock().unwrap().push((c, "statement")) }
                break;
            }
            self.drop_to(old.0);
            let ok = attempt(|| { self.check_against(w, ty.unwrap()); let t = self.take(old.0); self.hard_kinds(t) & if boxes() { 7 } else { 15 } == 0 });   // the seal casts where a box opens
            self.k.mode = 0; self.k.eager = false;
            match ok { Ok(true) => { r = w; CHANGED.lock().unwrap().push((c, if st.fired { "body: case analysis" } else { "body: idle cast" })); break } Err(f) if f.kind == "steps" => std::panic::resume_unwind(Box::new(f)), _ => {} }
        }
        let k = &mut self.k;
        k.trail.truncate(old.0);
        (k.eager, k.mode, k.proofs, k.minimize) = (old.1, old.2, old.3, old.4);
        r
    }
    /// Lean's body of Quot.rec, where a term has it written out, as Quot.rec, which base makes primitive.
    pub(crate) fn refold(&mut self, c: Name, raw: Raw, e: E, what: &'static str) -> E {
        let e = self.by_fields(c, raw, e);
        static MARK: OnceLock<Option<(Name, Name)>> = OnceLock::new();
        let Some((mark, indep)) = *MARK.get_or_init(|| find("Quot.indepCoherent").zip(find("Quot.indep"))) else { return e };
        if !names(c, raw, 1, |k| k == indep) || show(c).starts_with("Quot.") { return e }
        fn go(c: &mut Cx, e: E, mark: Name, seen: &mut Map<E, E>) -> E {
            if let Some(&r) = seen.get(&e) { return r }
            let n = c.n(e).map(|x, _| go(c, x, mark, seen));
            let mut r = c.remk(e, n);
            let (_, xs) = c.spine(r);
            if xs.len() == 6 && c.is(r, "Eq.rec") && c.is(xs[1], "PSigma.fst") && c.is(xs[3], "PSigma.snd") {
                let (l, l2) = (*c.spine(xs[1]).1.last().unwrap(), *c.spine(xs[3]).1.last().unwrap());
                let mut ys = c.spine(l).1;
                if let Some(p) = ys.get_mut(4).filter(|p| c.head_const(**p).is_some_and(|k| k != mark && matches!(decl(k).kind, Kind::Thm(_)))) {
                    let (h, zs) = c.spine(*p);
                    let Const(k, ls) = c.n(h) else { unreachable!() };
                    let v = c.const_value(k, ls).unwrap();
                    *p = c.beta(v, &zs)
                }
                if l == l2 && ys.len() == 6 && c.is(l, "Quot.lift") && ys[5] == xs[4] && c.head_const(ys[4]) == Some(mark) {
                    let (h, mut zs) = c.spine(ys[4]);
                    let (Const(_, ls), rec) = (c.n(h), named("Quot.rec")) else { unreachable!() };
                    let ls: Vec<L> = decl(rec).levels.iter().map(|u| c.lss[ls as usize][decl(mark).levels.iter().position(|v| v == u).unwrap()]).collect();
                    zs.push(xs[4]);
                    if zs.len() == 6 { r = c.call("Quot.rec", &ls, &zs) }
                }
            }
            seen.insert(e, r);
            r
        }
        let r = go(self, e, mark, &mut Map::default());
        if r != e { CHANGED.lock().unwrap().push((c, what)) }
        r
    }
    /// A case analysis on a structure whose twin has no η, at a motive that does not name it, goes by the fields.
    fn by_fields(&mut self, c: Name, raw: Raw, e: E) -> E {
        /// the structure, the places of the major and the minor premise; a matcher has none
        static CASES: OnceLock<Map<Name, Option<(Name, usize, usize)>>> = OnceLock::new();
        if !crate::base::twins() { return e }
        let cases = CASES.get_or_init(|| {
            let (all, mut m) = (crate::items::all_constants(), Map::default());
            for &s in all.iter().filter(|&&s| crate::base::made(s).is_some() && !crate::base::view(s)) {
                let Kind::Ind(i) = &decl(s).kind else { unreachable!() };
                for (x, a, b) in [("rec", 2, 1), ("casesOn", 1, 2), ("recOn", 1, 2)] { if let Some(k) = find(&format!("{}.{x}", show(s))) { m.insert(k, Some((s, i.params + a, i.params + b))); } }
            }
            let more: Vec<Name> = all.iter().copied().filter(|&k| decl(k).matcher && matches!(decl(k).kind, Kind::Def(v, _) if env().names_any(v, |x| m.contains_key(&x)))).collect();
            m.extend(more.into_iter().map(|k| (k, None)));
            m
        });
        if cases.contains_key(&c) || !env().names_any(raw, |k| cases.contains_key(&k)) { return e }
        fn go(c: &mut Cx, e: E, cases: &Map<Name, Option<(Name, usize, usize)>>, left: &mut u32, seen: &mut Map<E, E>) -> E {
            if let Some(&r) = seen.get(&e) { return r }
            let (h, xs) = c.spine(e);
            let r = if xs.is_empty() { let n = c.n(e).map(|x, _| go(c, x, cases, left, seen)); c.remk(e, n) } else {
                let h = go(c, h, cases, left, seen);
                let xs: Vec<E> = xs.iter().map(|&x| go(c, x, cases, left, seen)).collect();
                let plain = c.apps(h, &xs);
                match c.n(h) {
                    Const(k, ls) => match cases.get(&k) {
                        Some(&Some((s, major, minor))) if c.made(s, h) => {
                            let (n, z) = (major.max(minor) + 1, c.lzero());
                            let one = c.lsucc(z);
                            let [a, b] = [z, one].map(|l| { let x = c.mk(Sort(l)); xs.get(n - 3).map(|&m| { let m = c.beta(m, &[x]); c.head_beta(m) }) });
                            if xs.len() < n || a != b { *left += 1; plain } else {
                                let Kind::Ctor { params, fields, .. } = decl(ctors(s)[0]).kind else { unreachable!() };
                                let (f, ys) = c.spine(xs[major]);
                                let fs: Vec<E> = if c.head_const(f) == Some(ctors(s)[0]) && ys.len() == params + fields { ys[params..].to_vec() } else { (0..fields).map(|i| c.mk(Proj(s, i as u32, xs[major]))).collect() };
                                c.beta(xs[minor], &[&fs[..], &xs[n..]].concat())
                            }
                        }
                        Some(None) if xs.len() >= env().binders(decl(k).ty).len() => {
                            let v = c.const_value(k, ls).unwrap();
                            let (v, mut more) = (c.beta(v, &xs), 0);
                            let r = go(c, v, cases, &mut more, &mut Map::default());
                            if more == 0 && r != v { r } else { *left += more; plain }
                        }
                        _ => plain,
                    },
                    _ => plain,
                }
            };
            seen.insert(e, r);
            r
        }
        go(self, e, cases, &mut 0, &mut Map::default())
    }
    fn has_cast(&self, e: E, st: &mut St) -> bool {
        match self.n(e) {
            Const(c, _) => casts().contains_key(&c) || confusion(c),
            App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..) => {
                if let Some(&r) = st.has.get(&e) { return r }
                let mut r = false;
                self.n(e).map(|x, _| { r = r || self.has_cast(x, st); x });
                st.has.insert(e, r);
                r
            }
            _ => false,
        }
    }
    fn next_level(&self, st: &St) -> u32 { st.ctx.last().map_or(0, |&x| self.level(x)) + 1 }
    fn dc(&mut self, e: E, st: &mut St) -> E {
        if !self.has_cast(e, st) { return e }
        if let Some(&r) = st.done.get(&e) { return r }
        let r = if self.is_proof(e) != st.proofs { e } else {
            match self.n(e) {
                Lam(a, b) | Pi(a, b) | Let(a, _, b) => {
                    let (a, level) = (self.dc(a, st), self.next_level(st));
                    let v = if let Let(_, v, _) = self.n(e) { self.dc(v, st) } else { 0 };
                    let x = if let Let(..) = self.n(e) { self.let_local(level, a, v, 0) } else { self.local(level, a, 0) };
                    let b = self.kinst(b, &[x]);
                    if let (true, Some(n)) = (st.proofs, self.binder_name(e)) { st.names.insert(x, n); }
                    st.ctx.push(x);
                    let b = self.dc(b, st);
                    st.ctx.pop();
                    let b = self.abstr(b, &[x]);
                    self.remk(e, match self.n(e) { Lam(..) => Lam(a, b), Pi(..) => Pi(a, b), _ => Let(a, v, b) })
                }
                Proj(s, i, x) => { let x = self.dc(x, st); self.mk(Proj(s, i, x)) }
                App(..) => {
                    let (h, xs) = self.spine(e);
                    if let Some(r) = self.idle(h, &xs, st.proofs).or_else(|| self.direct_cases(h, &xs, st)) { self.dc(r, st) } else {
                        let h = self.dc(h, st);
                        let xs: Vec<E> = xs.iter().map(|&x| self.dc(x, st)).collect();
                        self.apps(h, &xs)
                    }
                }
                _ => e,
            }
        };
        st.done.insert(e, r);
        r
    }
    /// A proof with its case analyses at variable indices made direct. ctx: the variables in scope, by level, with their names.
    pub(crate) fn direct_proof(&mut self, e: E, ctx: &[E], names: Map<E, Name>) -> E {
        let mut st = St { cases: true, proofs: true, ctx: ctx.to_vec(), names, ..St::default() };
        let r = self.quiet(|c| c.dc(e, &mut st));
        if st.fired { r } else { e }
    }
    fn name_binders(&mut self, mut e: E, xs: &[E], names: &Map<E, Name>) {
        for x in xs { let (Lam(_, b) | Pi(_, b)) = self.n(e) else { return }; if let Some(&n) = names.get(x) { self.named.entry(e).or_insert(n); } e = b }
    }
    fn idle(&mut self, h: E, xs: &[E], written: bool) -> Option<E> {
        let Const(c, _) = self.n(h) else { return None };
        if confusion(c) {
            let mut e = self.apps(h, xs);
            loop {
                e = self.whc(e, false);
                let h = self.head(e);
                let Const(d, _) = self.n(h) else { return Some(e) };
                if ci(d).kind == CK::Rec { return None }
                if !(ci(d).kind == CK::Def && (confusion(d) || decl(d).aux_rec || casts().contains_key(&d) || !written && show(d) == "id")) { return Some(e) }
                e = self.unfold(e, h)
            }
        }
        let &(a, b, x, n) = casts().get(&c)?;
        if written { return (xs.len() >= n && xs[a] == xs[b]).then(|| self.kbeta(xs[x], &xs[n..])) }
        (xs.len() >= n && self.bounded(100_000, |c| c.in_mode(SOFT, |c| c.deq(xs[a], xs[b]))) == Some(true)).then(|| self.kbeta(xs[x], &xs[n..]))
    }
    fn mentions(&mut self, e: E, xs: &[E]) -> bool { if self.k.minimize { self.k.steps += 200; self.tick() } let mut s = xs.to_vec(); s.sort_by_key(|&x| self.level(x)); self.abstr(e, &s) != e }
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
    /// I.casesOn (fun is' x' => is = is' → x ≍ x' → G) is x minors rfl … as I.casesOn (fun is x => G) is x minors'.
    fn direct_cases(&mut self, h: E, xs: &[E], st: &mut St) -> Option<E> {
        let Const(c, ls) = self.n(h) else { return None };
        let sparse = !st.proofs && show(c).contains("._sparseCasesOn");
        if !st.cases || !decl(c).aux_rec && !sparse { return None }
        let (i, all) = if !sparse { (find(show(c).strip_suffix(".casesOn")?)?, 0) } else {
            // the result is the motive at the indices and the major premise
            let t = self.const_type(c, ls);
            let (ys, r) = self.open_pis(t, 1, usize::MAX);
            let x = *self.spine(r).1.last()?;
            (self.head_const(self.local_type(x))?, ys.len())
        };
        let Kind::Ind(ind) = &decl(i).kind else { return None };
        let (p, n) = (ind.params, ind.indices + 1);
        let k = if sparse { all - p - 1 - n } else { ind.ctors.len() };
        if n == 1 && st.proofs || xs.len() < p + 1 + 2 * n + k || decl(c).levels.len() == decl(i).levels.len() && !st.proofs { return None }
        let (args, minors, base) = (&xs[p + 1..p + 1 + n], &xs[p + 1 + n..p + 1 + n + k], self.next_level(st));
        let (mut ixs, mut vars, mut terms) = (vec![], vec![], vec![]);
        for &a in args { ixs.push(self.pattern(a, true, !st.proofs, &mut vars, &mut terms)?) }
        if !terms.is_empty() { return self.generalized(h, xs, terms, args[n - 1], st) }
        let vars = &vars[..];
        if !matches!(ixs[n - 1], Ix::Var(_)) || !(0..vars.len()).all(|j| matches!(self.n(vars[j]), Local(..)) && !vars[..j].contains(&vars[j])) { return None }
        if xs[..p].iter().any(|&x| self.mentions(x, vars)) { return None }
        let plain = ixs.iter().all(|x| matches!(x, Ix::Var(_)));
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
        // the variables that hang on those taken apart, and are used
        let (mut hang, mut all) = (vec![], vars.to_vec());
        for y in st.ctx.clone() {
            if vars.contains(&y) { continue }
            let t = self.local_type(y);
            if let LetLocal(_, _, v) = self.n(y) { let v = self.lets[v as usize].0; if self.mentions(v, &all) || self.mentions(t, &all) { return None } }
            if self.mentions(t, &all) { hang.push(y); all.push(y) }
        }
        for &x in vars { let t = self.local_type(x); if self.mentions(t, &hang) { return None } }
        let (mut used, mut users) = (vec![], minors.to_vec());
        users.push(goal);
        for &y in hang.iter().rev() { if users.clone().iter().any(|&u| self.mentions(u, &[y])) { used.insert(0, y); users.push(self.local_type(y)) } }
        let g = self.bind(Pi, &used, goal);
        let mut levels = self.ls(ls);
        let level = self.sort_of(g);
        if decl(c).levels.len() > decl(i).levels.len() { levels[0] = level }
        let fam = self.local_type(own[n - 1]);
        let fam = self.bind(Lam, &own[..n - 1], fam);
        let mut cs = Cases { ixs, own: own.clone(), fam, goal, used: used.clone(), level, old: xs[p], motive: 0 };
        let g = self.new_motive(&cs, &[], vec![], &[], &[], base + n as u32)?;
        let g = self.kbeta(g, &own[n - 1..]);
        let motive = self.bind(Lam, &own, g);
        cs.motive = motive;
        if st.proofs { self.name_binders(motive, &[args, &used].concat(), &st.names) }
        // the minor premises, read off the type at a variable for the motive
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
            if st.proofs { self.name_binders(b, &used, &st.names) }
            let made = self.bind(Lam, &fields, b);
            if st.proofs {
                let (mut old, mut names) = (minor, Map::default());
                for &f in &fields { let Lam(_, r) = self.n(old) else { break }; if let Some(n) = self.binder_name(old) { names.insert(f, n); } old = r }
                self.name_binders(made, &fields, &names)
            }
            out.push(made);
            ys.push(minor);
            t = r
        }
        out.extend(&used);
        out.extend(&xs[p + 1 + 2 * n + k..]);
        let h = self.konst(c, &levels);
        st.fired = true;
        Some(self.apps(h, &out))
    }
    /// The constructor, levels, parameters and fields of what e reduces to.
    fn as_con(&mut self, e: E) -> Option<(Name, Ls, Vec<E>, Vec<E>)> {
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
    fn split(&mut self, (j, ls, ps): (Name, Ls, &[E]), m: E, x: E, level: u32, mut f: impl FnMut(&mut Cx, Name, &[E], E, u32) -> Option<E>) -> Option<E> {
        let result = self.kbeta(m, &[x]);
        let mut levels = vec![self.sort_of(result)];
        levels.extend(self.ls(ls));
        let mut out = ps.to_vec();
        out.extend([m, x]);
        for &c in ctors(j) {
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
    /// An index as constructors over variables; what is neither goes to terms.
    fn pattern(&mut self, a: E, top: bool, wide: bool, vars: &mut Vec<E>, terms: &mut Vec<E>) -> Option<Ix> {
        if let Local(..) = self.n(a) { vars.push(a); return Some(Ix::Var(a)) }
        if !top && !wide { return None }
        let con = self.as_con(a).filter(|x| matches!(decl(x.0).kind, Kind::Ctor { ind: j, .. } if matches!(&decl(j).kind, Kind::Ind(Ind { indices: 0, .. }))));
        let Some((c, ls, ps, zs)) = con else { if !wide { return None } terms.push(a); return Some(Ix::Var(a)) };
        let Kind::Ctor { ind: j, .. } = decl(c).kind else { unreachable!() };
        let zs = zs.into_iter().map(|z| self.pattern(z, false, wide, vars, terms)).collect::<Option<_>>()?;
        Some(Ix::Con(c, j, ls, ps, zs))
    }
    /// The case analysis with variables for the terms among its indices, and for all whose types hang on them.
    fn generalized(&mut self, h: E, xs: &[E], terms: Vec<E>, major: E, st: &mut St) -> Option<E> {
        let Local(..) = self.n(major) else { return None };
        let mut g = Gen { from: vec![], to: vec![], base: self.next_level(st), done: Map::default() };
        for t in terms { if !g.from.contains(&t) { self.give_way(t, &mut g) } }
        let ys: Vec<E> = xs.iter().map(|&x| self.general(x, g.base + 64, &mut g)).collect();
        if g.to.len() >= 64 { return None }
        let n = st.ctx.len();
        st.ctx.extend(&g.to);
        let e = self.apps(h, &ys);
        let r = if attempt(|| self.check(e)).is_ok() { self.direct_cases(h, &ys, st) } else { None };
        st.ctx.truncate(n);
        Some(self.replace(r?, &g.to, &g.from))
    }
    fn give_way(&mut self, e: E, g: &mut Gen) {
        let t = self.infer(e);
        let t = self.general(t, g.base + 64, g);
        let y = self.local(g.base + g.to.len() as u32, t, 0);
        g.from.push(e); g.to.push(y); g.done.insert(e, y);
    }
    fn general(&mut self, e: E, level: u32, g: &mut Gen) -> E {
        if let Some(&r) = g.done.get(&e) { return r }
        let mut r = match self.n(e) {
            Lam(a, b) | Pi(a, b) => {
                let a = self.general(a, level, g);
                let x = self.local(level, a, 0);
                let b = self.kinst(b, &[x]);
                let b = self.general(b, level + 1, g);
                let b = self.abstr(b, &[x]);
                self.remk(e, if let Lam(..) = self.n(e) { Lam(a, b) } else { Pi(a, b) })
            }
            Let(..) => { let b = self.zeta(e); self.general(b, level, g) }
            Proj(s, i, x) => { let x = self.general(x, level, g); self.mk(Proj(s, i, x)) }
            App(..) => { let (f, xs) = self.spine(e); let xs: Vec<E> = xs.iter().map(|&x| self.general(x, level, g)).collect(); self.apps(f, &xs) }
            _ => e,
        };
        if r == e && self.level(e) > 0 && self.level(e) < g.base && matches!(self.n(e), App(..) | Local(..)) {
            let t = self.infer(e);
            if self.general(t, level, g) != t { self.give_way(e, g); r = g.done[&e] }
        }
        g.done.insert(e, r);
        r
    }
    /// The family of goals over the major premise, at these values of the first indices; todo: their parts that are still to be taken apart.
    fn new_motive(&mut self, cs: &Cases, vals: &[E], mut todo: Vec<(Ix, E)>, from: &[E], to: &[E], level: u32) -> Option<E> {
        let (j, n) = (vals.len(), cs.own.len());
        let with = |xs: &[E], ys: &[E]| [xs, ys].concat();
        let over = |c: &mut Cx, vals: &[E], make: fn(E, E) -> N, b: E| { let t = c.kbeta(cs.fam, &with(vals, &cs.own[j..n - 1])); c.mk(make(t, b)) };
        let Some((ix, w)) = todo.pop() else {
            if j < n - 1 { return self.new_motive(cs, &with(vals, &cs.own[j..=j]), vec![(cs.ixs[j].clone(), cs.own[j])], from, to, level) }
            let Ix::Var(major) = cs.ixs[j] else { unreachable!() };
            let t = self.kbeta(cs.fam, vals);
            let x = self.local(level, t, 0);
            let (mut from, mut to) = (with(from, &[major]), with(to, &[x]));
            let ds = self.copies(&cs.used, &mut from, &mut to, level + 1);
            let g = self.replace(cs.goal, &from, &to);
            let g = self.bind(Pi, &ds, g);
            return Some(self.bind(Lam, &[x], g));
        };
        let Ix::Con(c, ty, ls, ps, zs) = ix else { let Ix::Var(z) = ix else { unreachable!() }; return self.new_motive(cs, vals, todo, &with(from, &[z]), &with(to, &[w]), level) };
        for y in to.iter().copied().chain(todo.iter().map(|x| x.1)) { let t = self.local_type(y); if self.mentions(t, &[w]) { return None } }
        let s = self.mk(Sort(cs.level));
        let m = over(self, vals, Pi, s);
        let m = self.bind(Lam, &[w], m);
        self.split((ty, ls, &ps), m, w, level, |cx, d, ws, v, level| {
            let vals: Vec<E> = vals.iter().map(|&a| cx.subst(a, &[w], &[v])).collect();
            if d == c { return cx.new_motive(cs, &vals, todo.iter().cloned().chain(zs.iter().cloned().zip(ws.iter().copied()).rev()).collect(), from, to, level) }
            let unit = if cx.is_zero(cs.level) { cx.call("True", &[], &[]) } else { cx.call("PUnit", &[cs.level], &[]) };
            Some(over(cx, &vals, Lam, unit))
        })
    }
    /// The old minor premise b at the fields of its constructor, whose indices and application are 'at'.
    fn new_minor(&mut self, cs: &Cases, fields: &[E], at: &[E], b: E, level: u32) -> Option<E> {
        let (mut from, mut to, n) = (vec![], vec![], at.len());
        let mut todo: Vec<(&Ix, E)> = cs.ixs.iter().zip(at.iter().copied()).rev().collect();
        while let Some((ix, a)) = todo.pop() {
            let Ix::Con(c, ty, ls, ps, zs) = ix else { let Ix::Var(z) = ix else { unreachable!() }; from.push(*z); to.push(a); continue };
            match self.as_con(a) {
                Some((d, _, _, ws)) if d == *c => todo.extend(zs.iter().zip(ws).rev()),
                Some(_) => return Some(if self.is_zero(cs.level) { self.call("True.intro", &[], &[]) } else { self.call("PUnit.unit", &[cs.level], &[]) }),
                None => {
                    let f = self.whnf(a);
                    if !fields.contains(&f) { return None }
                    let mut hang = vec![f];
                    for &g in fields { let t = self.local_type(g); if self.mentions(t, &hang) { hang.push(g) } }
                    let hang = &hang[1..];
                    let m = self.kbeta(cs.motive, at);
                    let m = self.bind(Pi, hang, m);
                    let m = self.bind(Lam, &[f], m);
                    let r = self.split((*ty, *ls, ps), m, f, level, |cx, _, ws, v, level| {
                        let (mut from, mut to) = (vec![f], vec![v]);
                        let ds = cx.copies(hang, &mut from, &mut to, level);
                        let at: Vec<E> = at.iter().map(|&a| cx.replace(a, &from, &to)).collect();
                        let b = cx.replace(b, &from, &to);
                        let r = cx.new_minor(cs, &[fields, ws, &ds].concat(), &at, b, level + ds.len() as u32)?;
                        Some(cx.bind(Lam, &ds, r))
                    })?;
                    return Some(self.apps(r, hang));
                }
            }
        }
        let ds = self.copies(&cs.used, &mut from, &mut to, level);
        let e = self.kbeta(cs.old, at);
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
