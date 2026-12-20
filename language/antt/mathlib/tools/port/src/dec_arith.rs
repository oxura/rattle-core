// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The decompiler's rules for arithmetic: what ring, linarith, norm_num and their like leave, as calls of antt's solvers. The solvers in base/solve predict what these accept.
use crate::big::Big;
use crate::env::*;
use crate::level;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::LazyLock;

#[derive(Default)]
pub struct Memo { fam: Map<E, u32>, size: Map<E, u32>, failed: Set<(E, E)>, trust: bool, hope: bool, classes: Vec<(E, E)>, denied: Vec<E>, named: Vec<E>, opaque: bool, strict: u32, busy: bool, spent: u64, most: Option<usize>, pub base: u32, entered: bool, steps: u32, types: Vec<E>, written: bool, left: u32, shut: Map<E, bool>,
    /// The operations that reify is to read, and those that the proof's line opens.
    read: Set<Name>, opened: Set<Name> }
const RING: u32 = 1; const LIN: u32 = 2; const NUM: u32 = 4; const FIELD: u32 = 8; const OMEGA: u32 = 16; const GRIND: u32 = 32; const ABEL: u32 = 64;
/// The family of each name, by the tactic whose lemma it is.
static FAMILY: LazyLock<Vec<u32>> = LazyLock::new(|| env().names.iter().map(|s| {
    let s = if s.starts_with("_private.") { s.find(".0.").map_or(&s[..], |k| &s[k + 3..]) } else { s };
    [(RING, "Mathlib.Tactic.Ring Mathlib.Tactic.LinearCombination Mathlib.Tactic.Polyrith Mathlib.Tactic.Algebra Lean.Data.AC Nat.Linear Nat.Internal.Linear"),
     (LIN, "Mathlib.Tactic.Linarith Linarith. CancelDenoms Mathlib.Tactic.CancelDenoms"), (NUM, "Mathlib.Meta.NormNum Mathlib.Meta.Positivity"), (FIELD, "Mathlib.Tactic.FieldSimp"),
     (OMEGA, "Lean.Omega Int.Linear Int.Internal.Linear"), (GRIND, "Lean.Grind Nat.ToInt"), (ABEL, "Mathlib.Tactic.Abel Mathlib.Tactic.Module")]
        .iter().find(|f| f.1.split(' ').any(|p| s.starts_with(p))).map_or(0, |f| f.0)
}).collect());
/// The modules on which the solver in the module `name` rests: they cannot call it.
fn below(name: &str) -> Vec<bool> {
    let ms = &env().modules;
    let mut r = vec![false; ms.len()];
    let Some(m) = ms.iter().position(|m| m.name == name) else { return vec![true; ms.len()] };
    let mut todo = vec![m as u32];
    while let Some(m) = todo.pop() { if !std::mem::replace(&mut r[m as usize], true) { todo.extend(&ms[m as usize].imports) } }
    // nor can those that stand before the last one that it names
    let ours = |m: usize| ms[m].name.starts_with("Tr");
    let named = (0..ms.len()).filter(|&m| r[m] && ours(m)).flat_map(|m| &ms[m].decls).flat_map(|&c| { let d = decl(c); let mut v = env().constants(d.ty); if let Kind::Thm(x) | Kind::Def(x, _) = d.kind { v.extend(env().constants(x)) } v });
    let last = named.filter_map(|c| env().decls[c as usize].as_ref()).map(|d| d.module as usize).filter(|&m| !ours(m)).max().unwrap_or(0);
    if logs("arith") { eprintln!("{name} stands after {}", ms[last].name) }
    for m in 0..=last { r[m] |= !ours(m) }
    r
}
static BELOW: LazyLock<[Vec<bool>; 7]> = LazyLock::new(|| [below("TrRing"), below("TrLin"), below("TrField"), below("TrOmega"), below("TrAbel"), below("TrLogic"), below("TrInt")]);
fn after(t: &Tr, ms: &str) -> bool { let here = decl(level::item_const(t.l.item).0).module as usize; !env().modules[here].name.starts_with("Tr") && ms.split(' ').all(|m| env().modules.iter().position(|x| x.name == m).is_some_and(|i| i < here)) }
fn may(t: &Tr, k: usize) -> bool {
    static LAST: LazyLock<usize> = LazyLock::new(|| "Field.Defs CharZero.Defs Module.Defs Order.Ring.Defs".split(' ').map(|m| env().modules.iter().position(|x| x.name == format!("Mathlib.Algebra.{m}")).unwrap_or(usize::MAX)).max().unwrap());
    let here = decl(level::item_const(t.l.item).0).module as usize;
    if [0, 1, 2, 4].contains(&k) { here > *LAST && !env().modules[here].name.starts_with("Tr") } else { !BELOW[k][here] }
}
fn log(t: &mut Tr, what: &str) { if logs("arith") { eprintln!("arith\t{}\t{what}", show(level::item_const(t.l.item).0)) } }

/// A theorem that a tactic has made of a part of its proof.
fn aux(c: Name) -> bool { let s = show(c).rsplit('.').next().unwrap(); matches!(decl(c).kind, Kind::Thm(_)) && (s.starts_with("_proof_") || s.starts_with("_abel_")) }
/// Its families and its weight.
fn inner(c: Name) -> (u32, u32) {
    static SEEN: LazyLock<std::sync::RwLock<Map<Name, (u32, u32)>>> = LazyLock::new(Default::default);
    if let Some(&r) = SEEN.read().unwrap().get(&c) { return r }
    let Kind::Thm(v) = decl(c).kind else { unreachable!() };
    let r = env().constants(v).into_iter().fold((0, 1), |(f, w), k| if env().decls[k as usize].is_none() { (f, w) } else if aux(k) { let r = inner(k); (f | r.0, w + r.1) }
        else { (f | FAMILY[k as usize], w + matches!(decl(k).kind, Kind::Thm(_)) as u32) });
    SEEN.write().unwrap().insert(c, r);
    r
}
/// e with such a theorem at its head opened.
fn opened(t: &mut Tr, e: E) -> E {
    let (h, xs) = t.cx.spine(e);
    let Const(c, ls) = t.cx.n(h) else { return e };
    if !aux(c) { return e }
    let (Kind::Thm(v), ls) = (&decl(c).kind, t.cx.ls(ls)) else { unreachable!() };
    let v = t.cx.import(*v, &decl(c).levels, &ls);
    t.cx.beta(v, &xs)
}
/// The families of solvers' lemmas that e names.
fn fam(t: &mut Tr, e: E) -> u32 {
    if let Some(&f) = t.l.dec.arith.fam.get(&e) { return f }
    deep();
    let f = match t.cx.n(e) {
        Const(c, _) => if aux(c) { inner(c).0 } else { FAMILY[c as usize] },
        Local(..) | LetLocal(..) => 0,
        n => { let mut xs = vec![]; n.map(|x, _| { xs.push(x); x }); xs.into_iter().fold(0, |f, x| f | fam(t, x)) }
    };
    t.l.dec.arith.fam.insert(e, f);
    f
}
/// The number of lemmas applied in a proof, up to a thousand: about what its text would come to.
fn weight(t: &mut Tr, e: E) -> u32 {
    if let Some(&f) = t.l.dec.arith.size.get(&e) { return f }
    deep();
    let f = match t.cx.n(e) {
        Const(c, _) => if aux(c) { inner(c).1 } else { matches!(decl(c).kind, Kind::Thm(_)) as u32 },
        Local(..) | LetLocal(..) => 0,
        n => { let mut xs = vec![]; n.map(|x, _| { xs.push(x); x }); xs.into_iter().fold(0, |f, x| f + weight(t, x)).min(1000) }
    };
    t.l.dec.arith.size.insert(e, f);
    f
}
fn parts(t: &Tr, e: E) -> Option<(&'static str, Vec<E>)> { let (h, xs) = t.cx.spine(e); if let Const(c, _) = t.cx.n(h) { Some((show(c), xs)) } else { None } }
fn con2(t: &mut Tr, name: &str, f: impl FnOnce(&mut Tr) -> Vec<E>) -> E { let xs = f(t); con(t, name, &xs) }
fn lit(t: &mut Tr, n: u32) -> E { t.cx.nat(Big::of(n)) }
fn con(t: &mut Tr, name: &str, xs: &[E]) -> E { t.cx.call(name, &[], xs) }
/// What the searches for one of grind's proofs may take, in the kernel's steps.
const FUEL: u64 = 12_000_000;
fn sound(t: &mut Tr, e: E) -> bool { t.cx.quiet(|c| attempt(|| c.bounded(100_000, |c| c.check(e)).is_some()).unwrap_or(false)) }
/// Equal once some shut instances unfold, which the proof's line then names.
fn agree(t: &mut Tr, a: E, b: E, steps: u64) -> bool {
    let m = t.cx.mark();
    let r = t.cx.bounded(steps, |c| c.in_mode(crate::kernel::SOFT, |c| c.defeq(a, b))) == Some(true);
    let tr = t.cx.take(m);
    let r = r && !t.cx.is_hard(tr) && t.cx.shut_names(tr).iter().all(|&c| decl(c).instance || show(c).rsplit('.').next().unwrap().starts_with("inst") || show(c).contains(".to"));
    if r { t.cx.push(tr) }
    r
}
/// Equal by what unfolds everywhere.
fn alike(t: &mut Tr, a: E, b: E, steps: u64) -> bool {
    if a == b { return true }
    if t.l.dec.arith.spent > FUEL { return false }
    let was = t.cx.k.steps;
    let r = t.cx.openly(steps, |c| c.deq(a, b)) == Some(true) || ["LE.le", "LT.lt"].iter().any(|f| t.cx.is(a, f) && t.cx.is(b, f)) && agree(t, a, b, steps);
    t.l.dec.arith.spent += 20 + t.cx.k.steps - was;
    r
}

/// The structures that are known on a type.
#[derive(Default, Clone)]
struct Known { u: L, semiring: Option<E>, ring: Option<E>, semifield: Option<E>, field: Option<E>, char0: Option<E>, order: Option<E>, strict: Option<E>, mul_group: Option<E>, mul_monoid: Option<E>, lattice: Option<E>, sup: Option<E>, inf: Option<E>, partial: Option<E>, pre: Option<E>, group: Option<E>, monoid: Option<E>, modules: Vec<(E, E)> }
fn fixed(name: &str) -> &'static [&'static str] {
    match name {
        "Real" => &["Real.instField", "Real.commRing", "Real.linearOrder", "Real.instIsStrictOrderedRing"],
        "Rat" => &["Rat.instField", "Rat.commRing", "Rat.linearOrder", "Rat.instIsStrictOrderedRing", "Rat.instCharZero"],
        "Complex" => &["Complex.instField", "Complex.commRing", "Complex.instCharZero"],
        "Int" => &["Int.instCommRing", "Int.instLinearOrder", "Int.instIsStrictOrderedRing"],
        "Nat" => &["Nat.instCommSemiring"],
        "NNReal" => &["NNReal.instSemifield", "NNReal.instCommSemiring"],
        _ => &[],
    }
}
fn known(t: &mut Tr, a: E, within: &[E]) -> Known {
    let mut k = Known::default();
    let here = decl(level::item_const(t.l.item).0).module;
    let mut found: Vec<E> = vec![];
    // an abbreviation has the instances of what it stands for
    let bare = match t.cx.n(t.cx.head(a)) { Const(c, ls) if decl(c).red == Red::Reducible => { let xs = t.cx.spine(a).1; t.cx.quiet(|x| x.const_value(c, ls)).map_or(a, |v| t.cx.beta(v, &xs)) } _ => a };
    if let Const(c, _) = t.cx.n(a) { for n in fixed(show(c)) { if let Some(i) = find(n).filter(|&i| decl(i).module < here) { found.push(t.cx.konst(i, &[])) } } }
    let (mut todo, mut seen, mut left) = (within.iter().rev().copied().collect::<Vec<E>>(), Set::default(), 30_000);
    while let (Some(e), true) = (todo.pop(), left > 0) {
        if !seen.insert(e) { continue }
        left -= 1;
        match t.cx.n(e) {
            App(..) => {
                let (h, xs) = t.cx.spine(e);
                if let Const(c, _) = t.cx.n(h) {
                    if xs.contains(&a) || xs.contains(&bare) || xs.first().is_some_and(|&x| t.cx.head_const(x).is_some() && t.cx.head_const(x) == t.cx.head_const(a)) { for (b, &x) in env().binders(decl(c).ty).iter().zip(&xs) { if b.1 == Bi::Inst && t.cx.loose(x) == 0 && !found.contains(&x) { found.push(x) } } }
                } else { todo.push(h) }
                todo.extend(xs)
            }
            Local(_, ty, _) | LetLocal(_, ty, _) => todo.push(ty),
            n => { n.map(|x, _| { todo.push(x); x }); }
        }
    }
    for x in found {
        let ty = t.cx.quiet(|c| c.infer(x));
        let (h, xs) = t.cx.spine(ty);
        let Const(c, ls) = t.cx.n(h) else { continue };
        if show(c) == "Module" && xs[1] == a && !k.modules.iter().any(|m| m.0 == xs[0]) { k.modules.push((xs[0], x)) }
        if xs.first() != Some(&a) && xs.first() != Some(&bare) && !xs.first().is_some_and(|&x| t.cx.head_const(x).is_some() && t.cx.head_const(x) == t.cx.head_const(a) && alike(t, x, a, 2000)) { continue }
        let slot = match show(c) { "CommSemiring" => &mut k.semiring, "CommRing" => &mut k.ring, "Semifield" => &mut k.semifield, "Field" => &mut k.field,
            "CharZero" => &mut k.char0, "LinearOrder" => &mut k.order, "IsStrictOrderedRing" => &mut k.strict,
            "CommGroup" => &mut k.mul_group, "CommMonoid" => &mut k.mul_monoid, "Lattice" => &mut k.lattice, "SemilatticeSup" => &mut k.sup, "SemilatticeInf" => &mut k.inf, "PartialOrder" => &mut k.partial, "Preorder" => &mut k.pre, "AddCommGroup" => &mut k.group, "AddCommMonoid" => &mut k.monoid, _ => continue };
        if slot.is_none() { *slot = Some(x); k.u = t.cx.ls(ls)[0] }
    }
    if let (None, Some(f)) = (k.ring, k.field) { k.ring = Some(t.cx.call("Field.toCommRing", &[k.u], &[a, f])) }
    let partial = k.order.map(|o| t.cx.call("LinearOrder.toPartialOrder", &[k.u], &[a, o])).or(k.partial);
    if let (None, Some(f), Some(o), Some(s), true) = (k.char0, k.field, partial, k.strict, find("Solver.char_zero").is_some()) {
        let d = decl(named("Solver.char_zero"));
        let Kind::Thm(v) = d.kind else { unreachable!() };
        let v = t.cx.import(v, &d.levels, &[k.u]);
        k.char0 = Some(t.cx.beta(v, &[a, f, o, s]))
    }
    k
}

/// Reads terms of the type a as expressions. weak: as antt's reify reads them.
struct Reader { decimal: bool, unclear: bool, heads: Vec<E>, vecs: Option<(E, L, Vec<E>)>, a: E, weak: bool, ring: bool, field: bool, atoms: Vec<E>, exps: Vec<E>, ops: u32, inverse: bool }
fn place(t: &mut Tr, list: &mut Vec<E>, e: E) -> E {
    let at = list.iter().position(|&x| x == e).or_else(|| {
        let (h, n) = (t.cx.head(e), t.cx.spine(e).1.len());
        (0..list.len()).find(|&i| { let x = list[i]; t.cx.head_const(x).is_some() && t.cx.head_const(x) == t.cx.head_const(h) && t.cx.spine(x).1.len() == n && alike(t, x, e, 12_000) })
    }).unwrap_or_else(|| { list.push(e); list.len() - 1 });
    lit(t, at as u32)
}
/// Without a redex at the head: a λ applied, or a field of a written structure.
fn plainer(t: &mut Tr, e: E) -> E {
    let e = t.cx.head_beta(e);
    let (h, xs) = t.cx.spine(e);
    let (i, x, rest) = match t.cx.n(h) { Const(c, _) => match decl(c).proj { Some(p) if !p.class && xs.len() > p.params => (p.index, xs[p.params], &xs[p.params + 1..]), _ => return e }, Proj(_, i, x) => (i as usize, x, &xs[..]), _ => return e };
    let x = plainer(t, x);
    let (k, ys) = t.cx.spine(x);
    let Const(k, _) = t.cx.n(k) else { return e };
    let Kind::Ctor { params, fields, .. } = decl(k).kind else { return e };
    if ys.len() != params + fields { return e }
    let r = t.cx.apps(ys[params + i], rest);
    plainer(t, r)
}
fn numeral(t: &Tr, e: E) -> Option<E> {
    if let Nat(_) = t.cx.n(e) { return Some(e) }
    match parts(t, e)? { ("OfNat.ofNat", xs) if xs.len() == 3 && matches!(t.cx.n(xs[1]), Nat(_)) => Some(xs[1]), _ => None }
}
impl Reader {
    fn exp(&mut self, t: &mut Tr, e: E) -> E {
        let e = plainer(t, e);
        if let Some(n) = numeral(t, e) { return con(t, "Solver.Exp.lit", &[n]) }
        if t.cx.level(e) == 0 && t.cx.is(e, "HSub.hSub") { if let Some(n) = t.cx.openly(5000, |c| c.whnf(e)).filter(|&n| matches!(t.cx.n(n), Nat(_))) { return con(t, "Solver.Exp.lit", &[n]) } }
        if let Some((f, xs)) = parts(t, e) {
            let nat = |t: &Tr, k: usize| xs[..k].iter().all(|&x| t.cx.is(x, "Nat"));
            match (f, xs.len()) {
                ("Nat.succ", 1) => { let a = self.exp(t, xs[0]); return con(t, "Solver.Exp.succ", &[a]) }
                ("Nat.zero", 0) => { let z = lit(t, 0); return con(t, "Solver.Exp.lit", &[z]) }
                ("HAdd.hAdd", 6) if nat(t, 3) => {
                    let k = numeral(t, xs[5]).and_then(|n| if let Nat(i) = t.cx.n(n) { t.cx.nats[i as usize].small() } else { None });
                    if let Some(k) = k.filter(|&k| k <= if self.weak { 30 } else { 1 }) { let a = self.exp(t, xs[4]); return (0..k).fold(a, |a, _| con(t, "Solver.Exp.succ", &[a])) }
                    if !self.weak { let (a, b) = (self.exp(t, xs[4]), self.exp(t, xs[5])); return con(t, "Solver.Exp.add", &[a, b]) }
                }
                ("HMul.hMul", 6) if nat(t, 3) && !self.weak => { let (a, b) = (self.exp(t, xs[4]), self.exp(t, xs[5])); return con(t, "Solver.Exp.mul", &[a, b]) }
                ("HPow.hPow", 6) if nat(t, 3) && !self.weak => { let (a, b) = (self.exp(t, xs[4]), self.exp(t, xs[5])); return con(t, "Solver.Exp.pow", &[a, b]) }
                ("Nat.cast", 3) if nat(t, 1) => return self.exp(t, xs[2]),
                _ => {}
            }
        }
        let i = place(t, &mut self.exps, e);
        con(t, "Solver.Exp.nvar", &[i])
    }
    fn term(&mut self, t: &mut Tr, e: E) -> E {
        deep();
        let (e, a) = (plainer(t, e), self.a);
        if let Some((f, xs)) = parts(t, e) {
            let twin = xs.first().copied().filter(|&x| x != a && xs.len() >= 3 && t.cx.head_const(x).is_some() && alike(t, x, a, 300)).unwrap_or(a);
            let same = |k: usize| xs[..k].iter().all(|&x| x == a || x == twin);
            let two = match (f, xs.len()) {
                ("HAdd.hAdd", 6) if same(3) => "Solver.Expr.add", ("HMul.hMul", 6) if same(3) => "Solver.Expr.mul",
                ("HSMul.hSMul", 6) if same(3) && !t.cx.is(a, "Nat") && !t.cx.is(a, "Int") => "Solver.Expr.mul",
                ("HSub.hSub", 6) if same(3) && self.ring => "Solver.Expr.sub", ("HDiv.hDiv", 6) if same(3) && self.field => "Solver.Expr.div", _ => "",
            };
            if !two.is_empty() { self.note(t, e, 2); self.ops += 1; self.inverse |= two.ends_with("div"); let (x, y) = (self.term(t, xs[4]), self.term(t, xs[5]));
                // in ℚ, n • x and a / b both unfold to products
                self.unclear |= self.weak && t.cx.is(a, "Rat") && (two.ends_with("div") || t.cx.is(y, "Solver.Expr.inv")) && ["nat", "one", "zero"].iter().any(|k| t.cx.is(x, &format!("Solver.Expr.{k}")));
                return con(t, two, &[x, y]) }
            match (f, xs.len()) {
                ("Neg.neg", 3) if same(1) && self.ring => { self.note(t, e, 1); self.ops += 1; let x = self.term(t, xs[2]); return con(t, "Solver.Expr.neg", &[x]) }
                ("Inv.inv", 3) if same(1) && self.field => { self.note(t, e, 1); self.ops += 1; self.inverse = true; let x = self.term(t, xs[2]); return con(t, "Solver.Expr.inv", &[x]) }
                ("HPow.hPow", 6) if same(1) && t.cx.is(xs[1], "Nat") => { self.note(t, e, 2); self.ops += 1; let (x, n) = (self.term(t, xs[4]), self.exp(t, xs[5])); return con(t, "Solver.Expr.pow", &[x, n]) }
                ("HSMul.hSMul", 6) if xs[1] == a && t.cx.is(xs[0], "Nat") => { self.note(t, e, 2); self.ops += 1; let (n, x) = (self.exp(t, xs[4]), self.term(t, xs[5])); return con(t, "Solver.Expr.nsmul", &[n, x]) }
                ("OfNat.ofNat", 3) if same(1) && matches!(t.cx.n(xs[1]), Nat(_)) => {
                    if t.cx.is(xs[2], "Zero.toOfNat0") { return con(t, "Solver.Expr.zero", &[]) }
                    if t.cx.is(xs[2], "One.toOfNat1") { return con(t, "Solver.Expr.one", &[]) }
                    let n = con(t, "Solver.Exp.lit", &[xs[1]]);
                    return con(t, "Solver.Expr.nat", &[n])
                }
                ("OfScientific.ofScientific", 5) if same(1) && self.weak && self.field && after(t, "Mathlib.Algebra.Field.Rat Mathlib.Data.Rat.Cast.Defs") => if let (Some(m), Some(k)) = (numeral(t, xs[2]), numeral(t, xs[4])) {
                    (self.decimal, self.inverse, self.ops) = (true, true, self.ops + 1);
                    let ten = lit(t, 10);
                    let [m, ten, k] = [m, ten, k].map(|n| con(t, "Solver.Exp.lit", &[n]));
                    let [m, ten] = [m, ten].map(|n| con(t, "Solver.Expr.nat", &[n]));
                    let p = con(t, "Solver.Expr.pow", &[ten, k]);
                    return con(t, if t.cx.is(xs[3], "Bool.true") { "Solver.Expr.div" } else { "Solver.Expr.mul" }, &[m, p])
                },
                ("Zero.zero", 2) if same(1) => return con(t, "Solver.Expr.zero", &[]),
                ("One.one", 2) if same(1) => return con(t, "Solver.Expr.one", &[]),
                ("Nat.cast", 3) if same(1) => { let n = self.exp(t, xs[2]); return con(t, "Solver.Expr.nat", &[n]) }
                ("Int.ofNat", 1) if t.cx.is(a, "Int") => { let n = self.exp(t, xs[0]); return con(t, "Solver.Expr.nat", &[n]) }
                ("Nat.succ", 1) if t.cx.is(a, "Nat") => { let (x, o) = (self.term(t, xs[0]), con(t, "Solver.Expr.one", &[])); return con(t, "Solver.Expr.add", &[x, o]) }
                _ => {}
            }
        }
        if let Nat(_) = t.cx.n(e) { let n = con(t, "Solver.Exp.lit", &[e]); return con(t, "Solver.Expr.nat", &[n]) }
        let i = place(t, &mut self.atoms, e);
        con(t, "Solver.Expr.var", &[i])
    }
    /// A statement as a Fact.
    fn fact(&mut self, t: &mut Tr, p: E) -> Option<E> {
        let p = t.view(p);
        let (f, xs) = parts(t, p)?;
        let (c, n) = match (f, xs.len()) {
            ("LE.le", 4) => ("Solver.Fact.le", 2), ("LT.lt", 4) => ("Solver.Fact.lt", 2), ("Eq", 3) => ("Solver.Fact.eq", 1),
            ("And" | "TrBase.Times", 2) => { let (x, y) = (self.fact(t, xs[0])?, self.fact(t, xs[1])?); return Some(con(t, if f == "And" { "Solver.Fact.and" } else { "Solver.Fact.times" }, &[x, y])) }
            ("False", 0) => return Some(con(t, "Solver.Fact.no", &[])),
            ("True", 0) => return Some(con(t, "Solver.Fact.yes", &[])),
            _ => return None,
        };
        if xs[0] != self.a { return None }
        if n == 2 { self.note(t, p, 2) }
        let (x, y) = (self.term(t, xs[n]), self.term(t, xs[n + 1]));
        Some(con(t, c, &[x, y]))
    }
}
impl Reader {
    /// A term of a group or a module. whole: the scalars are numbers.
    fn vec(&mut self, t: &mut Tr, e: E, group: bool, whole: bool) -> E {
        deep();
        let (e, v) = (plainer(t, e), self.vecs.as_ref().unwrap().0);
        if let Some((f, xs)) = parts(t, e) {
            let same = |k: usize| xs[..k].iter().all(|&x| x == v);
            match (f, xs.len()) {
                ("HAdd.hAdd", 6) if same(3) => { self.note(t, e, 2); self.ops += 1; let (x, y) = (self.vec(t, xs[4], group, whole), self.vec(t, xs[5], group, whole)); return con(t, "Solver.Vec.add", &[x, y]) }
                ("HSub.hSub", 6) if same(3) && group => { self.note(t, e, 2); self.ops += 1; let (x, y) = (self.vec(t, xs[4], group, whole), self.vec(t, xs[5], group, whole)); return con(t, "Solver.Vec.sub", &[x, y]) }
                ("Neg.neg", 3) if same(1) && group => { self.note(t, e, 1); self.ops += 1; let x = self.vec(t, xs[2], group, whole); return con(t, "Solver.Vec.neg", &[x]) }
                ("OfNat.ofNat", 3) if same(1) && t.cx.is(xs[2], "Zero.toOfNat0") => return con(t, "Solver.Vec.zero", &[]),
                ("HSMul.hSMul", 6) if xs[1] == v && xs[0] == self.a && !whole => { self.note(t, e, 2); let (c, x) = (self.term(t, xs[4]), self.vec(t, xs[5], group, whole)); return con(t, "Solver.Vec.smul", &[c, x]) }
                ("HSMul.hSMul", 6) if xs[1] == v && t.cx.is(xs[0], "Nat") => { self.note(t, e, 2); let (c, x) = (self.exp(t, xs[4]), self.vec(t, xs[5], group, whole)); return con(t, "Solver.Vec.nsmul", &[c, x]) }
                _ => {}
            }
        }
        let i = place(t, &mut self.vecs.as_mut().unwrap().2, e);
        con(t, "Solver.Vec.vec", &[i])
    }
    /// A term of a commutative monoid or group that is written with products.
    fn prod(&mut self, t: &mut Tr, e: E, group: bool) -> E {
        deep();
        let (e, v) = (plainer(t, e), self.vecs.as_ref().unwrap().0);
        if let Some((f, xs)) = parts(t, e) {
            let same = |k: usize| xs[..k].iter().all(|&x| x == v);
            match (f, xs.len()) {
                ("HMul.hMul", 6) if same(3) => { self.note(t, e, 2); let (x, y) = (self.prod(t, xs[4], group), self.prod(t, xs[5], group)); return con(t, "Solver.Vec.add", &[x, y]) }
                ("HDiv.hDiv", 6) if same(3) && group => { self.note(t, e, 2); let (x, y) = (self.prod(t, xs[4], group), self.prod(t, xs[5], group)); return con(t, "Solver.Vec.sub", &[x, y]) }
                ("Inv.inv", 3) if same(1) && group => { self.note(t, e, 1); let x = self.prod(t, xs[2], group); return con(t, "Solver.Vec.neg", &[x]) }
                ("OfNat.ofNat", 3) if same(1) && t.cx.is(xs[2], "One.toOfNat1") => return con(t, "Solver.Vec.zero", &[]),
                ("HPow.hPow", 6) if same(1) && t.cx.is(xs[1], "Nat") => { self.note(t, e, 2); let (c, x) = (self.exp(t, xs[5]), self.prod(t, xs[4], group)); return con(t, "Solver.Vec.nsmul", &[c, x]) }
                ("HPow.hPow", 6) if same(1) && t.cx.is(xs[1], "Int") && group => { self.note(t, e, 2); let (c, x) = (self.term(t, xs[5]), self.prod(t, xs[4], group)); return con(t, "Solver.Vec.smul", &[c, x]) }
                _ => {}
            }
        }
        let i = place(t, &mut self.vecs.as_mut().unwrap().2, e);
        con(t, "Solver.Vec.vec", &[i])
    }
    /// A statement as a Claim.
    fn claim(&mut self, t: &mut Tr, p: E) -> Option<E> {
        let p = t.view(p);
        let (f, xs) = parts(t, p)?;
        match (f, xs.len()) {
            ("Eq", 3) if xs[0] == self.a => { let (x, y) = (self.term(t, xs[1]), self.term(t, xs[2])); Some(con(t, "Solver.Claim.eq", &[x, y])) }
            ("Eq", 3) if matches!(t.cx.n(xs[0]), Sort(_)) => { let (x, y) = (self.claim(t, xs[1])?, self.claim(t, xs[2])?); Some(con(t, "Solver.Claim.same", &[x, y])) }
            ("Not", 1) => { let ("Eq", ys) = parts(t, xs[0])? else { return None }; if ys[0] != self.a { return None } let (x, y) = (self.term(t, ys[1]), self.term(t, ys[2])); Some(con(t, "Solver.Claim.ne", &[x, y])) }
            ("And", 2) => { let (x, y) = (self.claim(t, xs[0])?, self.claim(t, xs[1])?); Some(con(t, "Solver.Claim.and", &[x, y])) }
            ("True", 0) => Some(con(t, "Solver.Claim.yes", &[])),
            _ => None,
        }
    }
}
fn int(t: &mut Tr, z: E) -> Option<E> {
    if let Some(n) = numeral(t, z) { return Some(con(t, "Int.ofNat", &[n])) }
    match parts(t, z)? {
        ("Neg.neg", xs) if xs.len() == 3 => { let Nat(i) = t.cx.n(numeral(t, xs[2])?) else { return None }; let p = t.cx.nats[i as usize].pred()?; let p = t.cx.nat(p); Some(con(t, "Int.negSucc", &[p])) }
        ("Int.ofNat" | "Int.negSucc", xs) if xs.len() == 1 && numeral(t, xs[0]).is_some() => Some(z),
        _ => None,
    }
}
fn list(t: &mut Tr, u: L, a: E, xs: &[E]) -> E { let nil = t.cx.call("List.nil", &[u], &[a]); xs.iter().rev().fold(nil, |l, &x| t.cx.call("List.cons", &[u], &[a, x, l])) }
fn shut(t: &mut Tr, f: E) -> bool {
    fn ok(t: &mut Tr, w: E, xs: &[E], fuel: u32, heads: &mut Vec<Name>) -> bool {
        if t.cx.level(w) < t.cx.level(xs[0]) || xs.contains(&w) { return true }
        let Some(w) = t.cx.openly(20_000, |c| c.whnf(w)) else { return false };
        if xs.contains(&w) { return true }
        let (h, ys) = t.cx.spine(w);
        fuel > 0 && match t.cx.n(h) {
            Const(c, _) => { let d = decl(c); heads.push(c); matches!(d.kind, Kind::Def(..) | Kind::Opaque(_) | Kind::Axiom | Kind::Ind(_)) && !d.matcher && !d.aux_rec && !(show(c).starts_with("Nat.") && crate::base::is_base(c)) }
            Proj(..) | Local(..) => t.cx.level(h) < t.cx.level(xs[0]),
            _ => false,
        } && ys.iter().all(|&y| ok(t, y, xs, fuel - 1, heads))
    }
    if let Some(&r) = t.l.dec.arith.shut.get(&f) { return r }
    let ty = t.cx.quiet(|c| c.infer(f));
    let l = t.cx.above(&[f, ty]);
    let (xs, _) = t.cx.open_pis(ty, l, 2);
    let w = t.cx.apps(f, &xs);
    let mut heads = vec![];
    let r = ok(t, w, &xs, 3, &mut heads) && !heads.iter().any(|c| t.l.dec.arith.opened.contains(c));
    if r { t.l.dec.arith.read.extend(heads) }
    t.l.dec.arith.shut.insert(f, r);
    r
}
impl Reader {
    fn note(&mut self, t: &mut Tr, e: E, k: usize) { if self.weak { let mut f = e; for _ in 0..k { let App(g, _) = t.cx.n(f) else { return }; f = g } if !self.heads.contains(&f) { self.heads.push(f) } } }
}

/// head is a solver's theorem at the arguments before its `Reified`, which is to take l to s and r to s2. The call, if the test passes.
fn call(t: &mut Tr, head: E, rd: &Reader, u: L, (l, r): (E, E), (s, s2): (E, E), test: bool) -> Option<(A, Sh, E)> {
    if rd.unclear || !rd.heads.iter().all(|&f| shut(t, f)) { return None }
    let ty = t.cx.quiet(|c| c.infer(head));
    let Pi(q, rest) = t.cx.n(ty) else { return None };
    let Pi(eq, _) = t.cx.n(rest) else { return None };
    let run = t.cx.spine(q).1[4];
    let (f, xs) = t.cx.spine(t.cx.spine(eq).1[1]);
    let goal = t.cx.apps(f, &[xs[0], l, r]);
    if test && t.l.dec.arith.spent > FUEL { return None }
    let was = t.cx.k.steps;
    let w = t.cx.quiet(|c| c.bounded(if test { 3_000_000 } else { 20_000_000 }, |c| c.whnf(goal)));
    t.l.dec.arith.spent += 2000 + t.cx.k.steps - was;
    let Some(w) = w else { log(t, "long"); return None };
    if !t.cx.is(w, "Bool.true") && !std::mem::take(&mut t.l.dec.arith.trust) { return None }
    let (nat, z) = (con(t, "Nat", &[]), t.cx.lzero());
    let (mut env, mut exps) = (list(t, u, rd.a, &rd.atoms), list(t, z, nat, &rd.exps));
    if let Some((v, w, xs)) = &rd.vecs {
        let (a, b) = (t.cx.call("List", &[u], &[rd.a]), t.cx.call("List", &[z], &[nat]));
        exps = t.cx.call("Prod.mk", &[u, z], &[a, b, env, exps]);
        env = list(t, *w, *v, xs)
    }
    for (x, y) in [(l, s), (r, s2)] { let v = t.cx.apps(run, &[env, exps, x]); if !rd.decimal && v != y && t.cx.openly(400_000, |c| c.deq(v, y)) != Some(true) && !(matches!(t.cx.n(rd.a), Sort(_)) && agree(t, v, y, 100_000)) { let s = parts(t, head).map_or("", |x| x.0); log(t, &format!("misread\t{s}")); return None } }
    if test { return Some((NONE, EL, 0)) }
    if logs("arith") {
        let mut f = parts(t, head).unwrap().0.to_string();
        for (k, w) in [("Solver.Exp.nvar", " ℕ-atom"), ("Solver.Expr.nsmul", " nsmul"), ("Solver.Exp.add", " exp-add"), ("Solver.Exp.mul", " exp-mul"), ("Solver.Fact.times", " product")] { if mentions(t, &[l, r], |s| s == k) { f.push_str(w) } }
        if !rd.weak { f.push_str(" written at "); let a = rd.vecs.as_ref().map_or(rd.a, |v| v.0); f.push_str(parts(t, a).map_or(if let Pi(..) = t.cx.n(a) { "a function type" } else { "a variable" }, |x| x.0)) }
        log(t, &format!("kind\t{f}"))
    }
    library(t, head, rd)
}
/// For the log: what the statement and the tree have in them that the solvers may not read.
fn why(t: &mut Tr, what: &str, p: E, e: E, k: &Known) {
    if !logs("arith") { return }
    let mut s = String::from(if k.field.is_some() { "field" } else if k.semifield.is_some() { "semifield" } else if k.ring.is_some() { "ring" } else if k.semiring.is_some() { "semiring" } else { "none" });
    if k.char0.is_none() { s.push_str(" any-char") }
    for (w, n) in [("ZPow.toPow", " zpow"), ("Int.cast", " int-cast"), ("Rat.cast", " rat-cast"), ("HSMul.hSMul", " smul"), ("Nat.rawCast", " raw"), ("OfScientific.ofScientific", " decimal"), ("Algebra.algebraMap", " algebraMap"), ("instSubNat", " nat-sub")] { if mentions(t, &[p], |x| x == w) { s.push_str(n) } }
    for (w, n) in [("Mathlib.Tactic.Ring.Common.atom_pf'", " +atoms"), ("Mathlib.Tactic.Ring.Common.smul_congr", " +smul"), ("Mathlib.Tactic.Ring.intCast_add", " +intCast"), ("Mathlib.Tactic.Ring.of_lift", " +lift"), ("Mathlib.Tactic.FieldSimp.NF.zpow_eq_eval", " +zpow"), ("Mathlib.Tactic.Module.NF.eval_algebraMap", " +tower")] { if mentions(t, &[e], |x| x == w) { s.push_str(n) } }
    if t.l.dec.arith.spent > FUEL { s.push_str(" out-of-fuel") }
    log(t, &format!("{what}\t{s}"))
}
fn reader(a: E, weak: bool, ring: bool, field: bool) -> Reader { Reader { decimal: false, unclear: false, heads: vec![], vecs: None, a, weak, ring, field, atoms: vec![], exps: vec![], ops: 0, inverse: false } }

/// a = b by normal forms.
fn ring(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    let ("Eq", xs) = parts(t, p)? else { return None };
    if xs.len() != 3 || !may(t, 0) { return None }
    const OPS: [&str; 11] = ["HAdd.hAdd", "HMul.hMul", "HSub.hSub", "HDiv.hDiv", "Neg.neg", "Inv.inv", "HPow.hPow", "HSMul.hSMul", "OfNat.ofNat", "Nat.cast", "Int.cast"];
    if !xs[1..].iter().any(|&x| parts(t, x).is_some_and(|f| OPS.contains(&f.0))) { return None }
    let by = fam(t, e) & (RING | NUM | FIELD | LIN | ABEL | GRIND | OMEGA) != 0;
    if weight(t, e) < if by { 2 } else { 4 } || t.l.dec.arith.failed.contains(&(xs[1], xs[2])) { return None }
    let o = opened(t, e);
    let (a, k) = (xs[0], known(t, xs[0], &[p, o]));
    if t.cx.is(a, "Nat") { if let Some(r) = natural(t, p, &xs) { return Some(r) } }
    for weak in [true, false] {
        let (field, ring) = (k.field.is_some() || k.semifield.is_some() && k.ring.is_none(), k.ring.is_some());
        let mut rd = reader(a, weak, ring, field);
        let (l, r) = (rd.term(t, xs[1]), rd.term(t, xs[2]));
        if rd.ops == 0 { break }
        let (name, ys): (&str, Vec<E>) = match (rd.inverse, k.field, k.semifield, k.ring, k.semiring, k.char0) {
            (true, Some(f), _, _, _, Some(c)) => ("by_field", vec![f, c]), (true, Some(f), ..) => ("by_field'", vec![f]),
            (true, None, Some(f), _, _, Some(c)) => ("by_semifield", vec![f, c]), (true, None, Some(f), ..) => ("by_semifield'", vec![f]),
            (_, _, _, Some(r), ..) => ("by_ring", vec![r]), (_, _, _, _, Some(s), _) => ("by_semiring", vec![s]),
            (_, _, Some(f), ..) => ("by_semifield'", vec![f]),
            _ => break,
        };
        let Some(key) = t.site(p, if weak { "ring" } else { "ring-sealed" }) else { continue };
        let head = t.cx.call(name, &[k.u], &[&[a], &ys[..], &xs[1..]].concat());
        if let Some((x, s, q)) = call(t, head, &rd, k.u, (l, r), (xs[1], xs[2]), false) { log(t, if weak { "ring" } else { "ring-sealed" }); return Some((t.mark(key, x), s, q)) }
    }
    if may(t, 2) && fam(t, e) & RING != 0 && fam(t, p) == 0 {
        let facts = rewrites(t, o, a);
        if !facts.is_empty() { if let Some(r) = settle(t, p, a, &k, &facts, p) { return Some(r) } }
    }
    if parts(t, e).is_some_and(|f| f.0 == "Mathlib.Tactic.Ring.of_eq") { why(t, "ring-failed", p, e, &k) }
    t.l.dec.arith.failed.insert((xs[1], xs[2]));
    None
}

/// What a certificate of linarith rests on.
#[derive(Clone, PartialEq)]
enum Leaf { One(E), Times(Box<Leaf>, Box<Leaf>) }
fn comparison(t: &mut Tr, p: E) -> Option<E> { let p = t.view(p); match parts(t, p)? { ("LE.le" | "LT.lt", xs) if xs.len() == 4 => Some(xs[0]), ("Eq", xs) if xs.len() == 3 => Some(xs[0]), _ => None } }
fn leaves(t: &mut Tr, e: E, casts: bool, out: &mut Vec<Leaf>) {
    deep();
    let e = t.cx.head_beta(e);
    if let Some((f, xs)) = parts(t, e) {
        let (n, f) = (xs.len(), f.strip_prefix("Mathlib.Tactic.Linarith.").unwrap_or(f));
        let ours = parts(t, e).unwrap().0.len() > f.len();
        match f {
            "eq_of_eq_of_eq" | "le_of_eq_of_le" | "lt_of_eq_of_lt" | "le_of_le_of_eq" | "lt_of_lt_of_eq" | "add_nonpos" | "add_lt_of_le_of_neg" | "add_lt_of_neg_of_le" | "add_neg" if ours => {
                leaves(t, xs[n - 2], casts, out); return leaves(t, xs[n - 1], casts, out)
            }
            "mul_neg" | "mul_nonpos" | "mul_eq" if ours => return leaves(t, xs[n - 2], casts, out),
            "sub_nonpos_of_le" | "sub_neg_of_lt" if ours => {
                // a fact that says so only once it is unfolded is stated
                let (q, App(g, x)) = (t.cx.quiet(|c| c.infer(xs[n - 1])), t.cx.n(e)) else { unreachable!() };
                let q = t.cx.head_beta(q);
                if comparison(t, q).is_none() { let ty = t.cx.quiet(|c| c.infer(g)); if let Pi(d, _) = t.cx.n(ty) { let z = t.cx.lzero(); let y = Leaf::One(t.cx.call("id", &[z], &[d, x])); if !out.contains(&y) { out.push(y) } return } }
                return leaves(t, xs[n - 1], casts, out)
            }
            "zero_lt_one" if ours => return,
            "sub_eq_zero_of_eq" | "neg_neg_of_pos" | "neg_nonpos_of_nonneg" | "le_of_lt" | "LT.lt.le" | "Eq.symm" | "id" | "Eq.le" | "Eq.ge" | "le_of_eq" | "ge_of_eq" => return leaves(t, xs[n - 1], casts, out),
            "Iff.mpr" if n == 4 && t.cx.is(xs[2], "neg_eq_zero") => return leaves(t, xs[3], casts, out),
            "Eq.mp" | "Eq.mpr" if n == 4 && casts => { let (a, b) = (comparison(t, xs[0]), comparison(t, xs[1])); if a.is_some() && a == b { return leaves(t, xs[3], casts, out) } }
            "mul_pos_of_neg_of_neg" | "mul_nonneg_of_nonpos_of_nonpos" | "zero_mul_eq" | "mul_zero_eq" => {
                let (mut a, mut b) = (vec![], vec![]);
                leaves(t, xs[n - 2], casts, &mut a); leaves(t, xs[n - 1], casts, &mut b);
                if a.len() == 1 && b.len() == 1 { let l = Leaf::Times(Box::new(a.remove(0)), Box::new(b.remove(0))); if !out.contains(&l) { out.push(l) } return }
            }
            _ => {}
        }
    }
    if !out.contains(&Leaf::One(e)) { out.push(Leaf::One(e)) }
}
/// The certificate under lt_irrefl.
fn certificate(t: &mut Tr, e: E) -> Option<E> {
    let e = t.cx.head_beta(e);
    match parts(t, e)? {
        ("Mathlib.Tactic.Linarith.lt_irrefl", xs) if xs.len() == 4 => match parts(t, xs[3])? { ("Eq.mp", ys) if ys.len() == 4 => Some(ys[3]), _ => None },
        ("id" | "False.elim", xs) if xs.len() == 2 => certificate(t, xs[1]),
        _ => None,
    }
}
fn joined(t: &mut Tr, l: &Leaf) -> (E, E) {
    match l {
        Leaf::One(e) => (*e, { let p = t.cx.quiet(|c| c.infer(*e)); t.cx.head_beta(p) }),
        Leaf::Times(a, b) => { let ((x, p), (y, q)) = (joined(t, a), joined(t, b)); (con(t, "TrBase.times", &[p, q, x, y]), con(t, "TrBase.Times", &[p, q])) }
    }
}
fn names_local(t: &Tr, l: &Leaf, x: E) -> bool {
    match l {
        Leaf::Times(a, b) => names_local(t, a, x) || names_local(t, b, x),
        Leaf::One(e) => { let (mut todo, mut seen) = (vec![*e], Set::default());
            while let Some(e) = todo.pop() { if e == x { return true } if t.cx.level(e) >= t.cx.level(x) && seen.insert(e) { t.cx.n(e).map(|y, _| { todo.push(y); y }); } }
            false }
    }
}
/// The goal g from the facts ls, over the type a.
fn linear(t: &mut Tr, site: E, a: E, ls: &[Leaf], g: E, within: &[E]) -> Option<(A, Sh, E)> {
    let k = known(t, a, within);
    let (order, strict) = (k.order?, k.strict?);
    let (name, inst) = match (k.field, k.ring) { (Some(f), _) => ("linarith", f), (_, Some(r)) => ("linarith_ring", r), _ => return None };
    let attempt = |t: &mut Tr, ls: &[Leaf], weak: bool, test: bool| -> Option<(A, Sh, E)> {
        let hs: Vec<(E, E)> = ls.iter().map(|l| joined(t, l)).collect();
        let all = hs.iter().rev().copied().reduce(|(y, q), (x, p)| (con(t, "TrBase.both", &[p, q, x, y]), con(t, "And", &[p, q])));
        let mut rd = reader(a, weak, true, k.field.is_some());
        let h = all.map_or_else(|| con(t, "True", &[]), |x| x.1);
        let (l, r) = (rd.fact(t, h)?, rd.fact(t, g)?);
        let head = match all { Some((x, _)) => t.cx.call(name, &[k.u], &[a, inst, order, strict, h, g, x]),
            None => t.cx.call(if k.field.is_some() { "by_numbers" } else { "by_numbers_ring" }, &[k.u], &[a, inst, order, strict, g]) };
        call(t, head, &rd, k.u, (l, r), (h, g), test)
    };
    for weak in [true, false] {
        let Some(key) = t.site(site, if weak { "linarith" } else { "linarith-sealed" }) else { continue };
        let mut ls = ls.to_vec();
        if attempt(t, &ls, weak, true).is_none() {
            let n = if ls.len() <= 12 { ls.len() } else { 0 };
            let mut sets: Vec<u32> = (0..1u32 << n).filter(|s| s.count_ones() <= 3 || s.count_ones() as usize == n - 1).collect();
            sets.sort_by_key(|s| s.count_ones());
            let some = |s: u32| ls.iter().enumerate().filter(|x| s >> x.0 & 1 == 1).map(|x| x.1.clone()).collect::<Vec<_>>();
            let Some(s) = sets.into_iter().find(|&s| n > 0 && attempt(t, &some(s), weak, true).is_some()) else { continue };
            ls = some(s);
        }
        let (x, s, p) = attempt(t, &ls, weak, false)?;
        log(t, if weak { "linarith" } else { "linarith-sealed" });
        return Some((t.mark(key, x), s, p))
    }
    None
}
fn linarith(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    if fam(t, e) & LIN == 0 || !may(t, 1) { return None }
    let (f, xs) = parts(t, e)?;
    let sides: &[E] = match (f, xs.len()) {
        ("le_of_not_gt" | "lt_of_not_ge", 5) => &xs[4..], ("Mathlib.Tactic.Linarith.eq_of_not_lt_of_not_gt", 6) => &xs[4..],
        ("Mathlib.Tactic.Linarith.lt_irrefl", 4) => &[], _ => return None };
    let a = xs[0];
    let g = if sides.is_empty() { con(t, "False", &[]) } else { let q = t.cx.quiet(|c| c.infer(e)); if comparison(t, p) == Some(a) { p } else { q } };
    for casts in [true, false] {
        let (mut ls, mut goals) = (vec![], vec![]);
        if sides.is_empty() { let c = certificate(t, e)?; leaves(t, c, casts, &mut ls) }
        for &side in sides {
            let side = match parts(t, side) { Some(("Not.intro" | "id", ys)) if ys.len() == 2 => ys[1], _ => side };
            let Lam(d, b) = t.cx.n(side) else { return None };
            let x = t.fresh(side, d, proof_tag(EL), &[e, p]);
            let b = t.cx.inst(b, &[x]);
            let c = certificate(t, b)?;
            let mut mine = vec![];
            leaves(t, c, casts, &mut mine);
            mine.retain(|l| *l != Leaf::One(x));
            goals.push(x);
            for l in mine { if !ls.contains(&l) { ls.push(l) } }
        }
        if casts && may(t, 3) {
            // facts on ℕ that were cast to ℤ
            let (mut facts, mut ok) = (vec![], true);
            for l in &ls { if let Leaf::One(x) = *l {
                if t.cx.is(x, "Mathlib.Tactic.Linarith.natCast_nonneg") { continue }
                let mut x = x;
                while let Some(y) = match parts(t, x) { Some(("Eq.mp" | "Iff.mpr" | "Iff.mp", ys)) if ys.len() == 4 => Some(ys[3]), Some(("lt_of_not_ge" | "le_of_not_gt", ys)) if ys.len() == 5 => Some(ys[4]), _ => None } { x = y }
                let q = t.cx.quiet(|c| c.infer(x));
                let q = t.cx.head_beta(q);
                let r = match parts(t, q) { Some(("Not", ys)) if ys.len() == 1 => ys[0], _ => q };
                if comparison(t, r).is_some_and(|a| t.cx.is(a, "Nat")) { if !goals.contains(&x) { facts.push((x, q)) } } else { ok = false; break }
            } else { ok = false; break } }
            if ok && (!facts.is_empty() || t.cx.is(a, "Nat")) && (t.cx.is(a, "Nat") || t.cx.is(g, "False")) {
                if let Some(key) = t.site(e, "omega") { let (r, s) = (tactic_call(t, "omega", g, &facts, &[], None, true), t.shape_of(g, Style::Native, false)); log(t, "omega-linarith"); return Some((t.mark(key, r), s, g)) }
            }
        }
        if ls.iter().any(|l| goals.iter().any(|&x| names_local(t, l, x))) { if casts { log(t, "linarith-goal-used") } return None }
        if let Some(r) = linear(t, e, a, &ls, g, &[g, e]) { return Some(r) }
        if !sides.is_empty() { let q = t.cx.quiet(|c| c.infer(e)); if q != g { if let Some(r) = linear(t, e, a, &ls, q, &[q, e]) { return Some(r) } } }
    }
    let s = t.cx.show(g, 5);
    log(t, &format!("linarith-failed\t{s}"));
    None
}
/// An order between numbers, or one that follows from no fact.
fn numbers(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    let q = t.view(p);
    if parts(t, e).is_some_and(|f| f.0.starts_with("Mathlib.Meta.NormNum.")) && may(t, 3) && weight(t, e) >= 3 {
        let r = match parts(t, q) { Some(("Not", ys)) if ys.len() == 1 => ys[0], _ => q };
        if comparison(t, r).is_some_and(|a| t.cx.is(a, "Nat") || t.cx.is(a, "Int")) && !mentions(t, &[r], |s| s == "HPow.hPow" || s.starts_with("Nat.") && s != "Nat.cast" || s.starts_with("Mathlib.")) {
            let key = t.site(q, "omega")?;
            let (x, s) = (tactic_call(t, "omega", p, &[], &[], None, true), t.shape_of(p, Style::Native, false));
            log(t, "omega-numbers");
            return Some((t.mark(key, x), s, p))
        }
    }
    let ("LE.le" | "LT.lt", xs) = parts(t, q)? else { return None };
    if xs.len() != 4 || fam(t, e) & (NUM | RING) == 0 || !may(t, 1) || weight(t, e) < 3 || t.l.dec.arith.failed.contains(&(q, q)) { return None }
    let r = linear(t, q, xs[0], &[], p, &[p, e]).or_else(|| numerals(t, e, q));
    if r.is_none() { t.l.dec.arith.failed.insert((q, q)); }
    r
}
thread_local! { static IN_DATA: std::cell::Cell<u32> = const { std::cell::Cell::new(0) } }
/// A proof inside data is compared with others, and a solver's is dear to compute: it keeps its lemma.
pub struct InData;
impl InData { #[inline] pub fn enter() -> InData { IN_DATA.set(IN_DATA.get() + 1); InData } }
impl Drop for InData { #[inline] fn drop(&mut self) { IN_DATA.set(IN_DATA.get() - 1) } }
fn any(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    deep();
    if let Some(r) = compared(t, e, p) { return Some(r) }
    if IN_DATA.get() > t.l.dec.arith.base { return None }
    // each outermost try has the fuel anew, and a full stack ends it alone
    if std::mem::replace(&mut t.l.dec.arith.busy, true) { return rules(t, e, p) }
    (t.l.dec.arith.spent, t.l.dec.arith.strict, t.l.dec.arith.most) = (0, 0, None);
    t.l.dec.arith.denied.clear();
    t.l.dec.arith.classes.clear();
    let r = attempt(|| rules(t, e, p));
    t.l.dec.arith.busy = false;
    match r { Ok(r) => r, Err(f) if f.kind == "deep" || f.kind == "hard-data" && fam(t, e) & GRIND != 0 => crate::fail!("arith", "deep"), Err(f) => std::panic::resume_unwind(Box::new(f)) }
}
/// An order between two small numerals of ℕ that a solver has proved: a test that computes, which may stand in data.
fn compared(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    if t.cx.level(p) > 0 || matches!(t.cx.n(e), Local(..) | Lam(..)) { return None }
    let q = t.view(p);
    let (f @ ("LE.le" | "LT.lt"), xs) = parts(t, q)? else { return None };
    if xs.len() != 4 || !t.cx.is(xs[0], "Nat") || fam(t, e) & (OMEGA | GRIND | NUM | LIN) == 0 || decl(level::item_const(t.l.item).0).module == decl(find("Nat.le_of_ble_eq_true")?).module { return None }
    let small = |t: &mut Tr, x: E| t.cx.openly(2000, |c| c.whnf(x)).is_some_and(|n| matches!(t.cx.n(n), Nat(i) if t.cx.nats[i as usize].small().is_some_and(|n| n < 300)) || t.cx.is(n, "Nat.zero"));
    if !small(t, xs[2]) || !small(t, xs[3]) { return None }
    let key = t.site(q, "compared")?;
    let a = if f == "LT.lt" { con(t, "Nat.succ", &[xs[2]]) } else { xs[2] };
    let (one, bool, yes) = ({ let z = t.cx.lzero(); t.cx.lsucc(z) }, con(t, "Bool", &[]), con(t, "Bool.true", &[]));
    let refl = t.cx.call("Eq.refl", &[one], &[bool, yes]);
    let x = con(t, "Nat.le_of_ble_eq_true", &[a, xs[3], refl]);
    let (x, s, p) = t.infer(x);
    Some((t.mark(key, x), s, p))
}
fn rules(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    if find("by_ring").is_none() || matches!(t.cx.n(e), Local(..)) || parts(t, e).is_some_and(|f| f.0.starts_with("TrBase.")) { return None }
    ring(t, e, p).or_else(|| abel(t, e, p)).or_else(|| products(t, e, p)).or_else(|| combination(t, e, p)).or_else(|| linarith(t, e, p)).or_else(|| numbers(t, e, p)).or_else(|| field(t, e, p)).or_else(|| cancel(t, e)).or_else(|| auto(t, e, p)).or_else(|| normalized(t, e, p)).or_else(|| plain(t, e, p))
}
fn left(t: &mut Tr, e: E) {
    let Some(c) = t.cx.head_const(e) else { return };
    let f = if aux(c) { inner(c).0 & (OMEGA | GRIND | ABEL) } else { FAMILY[c as usize] };
    if f != 0 && t.l.dec.arith.left & f == 0 && matches!(decl(c).kind, Kind::Thm(_)) { t.l.dec.arith.left |= f; log(t, &format!("left\t{}", if aux(c) { format!("aux {f}") } else { show(c).into() })) }
}
pub fn check(t: &mut Tr, e: E, p: E, s: Sh) -> Option<A> { let Some((x, s1, p1)) = any(t, e, p) else { left(t, e); return None }; Some(t.coerce(x, s1, p1, s, p)) }
pub fn infer(t: &mut Tr, e: E) -> Option<(A, Sh, E)> {
    if !matches!(t.cx.n(e), App(..)) || weight(t, e) < 2 { return None }
    let p = t.cx.quiet(|c| c.infer(e));
    let p = t.cx.head_beta(p);
    let Some((x, s, p)) = any(t, e, p) else { left(t, e); return None };
    let u = t.form_ty(s, p);
    Some((t.l.o.mk(AN::Ann(u, x)), s, p))
}

/// The proofs of a ≠ 0 that field_simp's lemmas take.
fn units(t: &mut Tr, e: E, a: E) -> Vec<E> {
    let (mut r, mut todo, mut seen) = (vec![], vec![e], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) || fam(t, e) & FIELD == 0 { continue }
        let App(..) = t.cx.n(e) else { t.cx.n(e).map(|x, _| { todo.push(x); x }); continue };
        let (h, xs) = t.cx.spine(e);
        let ours = matches!(t.cx.n(h), Const(c, _) if FAMILY[c as usize] == FIELD);
        for x in xs {
            if ours && t.cx.loose(x) == 0 && !r.contains(&x) && !t.cx.is(x, "one_ne_zero") && t.cx.is_proof(x) {
                let p = t.cx.quiet(|c| c.infer(x));
                if fam(t, p) & FIELD != 0 { todo.push(x); continue }
                let p = t.view(p);
                if let Some(("Not", ys)) = parts(t, p) { if matches!(parts(t, ys[0]), Some(("Eq", zs)) if zs[0] == a) { r.push(x) } }
            }
            todo.push(x)
        }
    }
    r
}
/// The equations by which ring_nf and field_simp have rewritten their atoms.
fn rewrites(t: &mut Tr, e: E, a: E) -> Vec<E> {
    let (mut r, mut todo, mut seen) = (vec![], vec![e], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) || fam(t, e) & (RING | FIELD) == 0 { continue }
        let x = match parts(t, e) {
            Some(("Mathlib.Tactic.Ring.Common.atom_pf'", xs)) if xs.len() > 4 => Some(xs[4]),
            Some(("Eq.trans", xs)) if xs.len() == 6 && t.cx.is(xs[5], "Mathlib.Tactic.FieldSimp.NF.atom_eq_eval") => Some(xs[4]),
            _ => None,
        };
        if let Some(x) = x.filter(|&x| t.cx.loose(x) == 0) {
            let q = t.cx.quiet(|c| c.infer(x));
            if matches!(parts(t, q), Some(("Eq", ys)) if ys[0] == a && ys[1] != ys[2]) && !r.contains(&x) { r.push(x) }
            continue
        }
        t.cx.n(e).map(|y, _| { todo.push(y); y });
    }
    r
}
fn settle(t: &mut Tr, site: E, a: E, k: &Known, facts: &[E], g: E) -> Option<(A, Sh, E)> {
    let f = k.field.or(k.ring)?;
    let attempt = |t: &mut Tr, facts: &[E], weak: bool, test: bool| -> Option<(A, Sh, E)> {
        let hs: Vec<(E, E)> = facts.iter().map(|&x| joined(t, &Leaf::One(x))).collect();
        let all = hs.iter().rev().copied().reduce(|(y, q), (x, p)| (con(t, "TrBase.both", &[p, q, x, y]), con(t, "And", &[p, q])));
        let yes = con(t, "True", &[]);
        let (x, h) = all.unwrap_or_else(|| (con(t, "True.intro", &[]), yes));
        let mut rd = reader(a, weak, true, k.field.is_some());
        let (l, r) = (rd.claim(t, h)?, rd.claim(t, g)?);
        let head = match k.char0 { _ if k.field.is_none() => t.cx.call("ring_using", &[k.u], &[a, f, h, g, x]),
            Some(c) if h == yes => t.cx.call("field_norm", &[k.u], &[a, f, c, g]), Some(c) => t.cx.call("field_simp₀", &[k.u], &[a, f, c, h, g, x]),
            None => t.cx.call("field_simp'", &[k.u], &[a, f, h, g, x]) };
        call(t, head, &rd, k.u, (l, r), (h, g), test)
    };
    for weak in [true, false] {
        let Some(key) = t.site(site, if weak { "field" } else { "field-sealed" }) else { continue };
        if attempt(t, facts, weak, true).is_none() { continue }
        let mut fs = facts.to_vec();
        for i in (0..if fs.len() <= 14 { fs.len() } else { 0 }).rev() { let x = fs.remove(i); if attempt(t, &fs, weak, true).is_none() { fs.insert(i, x) } }
        let (x, s, p) = attempt(t, &fs, weak, false)?;
        log(t, if weak { "field" } else { "field-sealed" });
        return Some((t.mark(key, x), s, p))
    }
    // what Lean's field_simp did, antt's may do, though base/solve doesn't predict it
    if std::mem::take(&mut t.l.dec.arith.hope) { for weak in [true, false] {
        let Some(key) = t.site(site, if weak { "field-try" } else { "field-try-sealed" }) else { continue };
        t.l.dec.arith.trust = true;
        let r = attempt(t, facts, weak, false);
        t.l.dec.arith.trust = false;
        if let Some((x, s, p)) = r { log(t, "field-try"); return Some((t.mark(key, x), s, p)) }
    } }
    None
}
fn field(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    if fam(t, e) & (FIELD | NUM) == 0 || !may(t, 2) || t.l.dec.arith.failed.contains(&(e, p)) { return None }
    let q = t.view(p);
    let (f, xs) = parts(t, q)?;
    let a = match (f, xs.len()) {
        ("Eq", 3) if matches!(t.cx.n(xs[0]), Sort(_)) => { if !t.cx.is(e, "Mathlib.Tactic.FieldSimp.eq_eq_cancel_eq") { return None } t.cx.spine(xs[1]).1[0] }
        ("Eq", 3) if fam(t, e) & FIELD != 0 => xs[0],
        ("Not", 1) if t.cx.is(xs[0], "Eq") && parts(t, e).is_some_and(|f| f.0.starts_with("Mathlib.Meta.")) => t.cx.spine(xs[0]).1[0],
        _ => return None,
    };
    if fam(t, p) & FIELD != 0 { return None }
    let k = known(t, a, &[p, e]);
    let mut facts = units(t, e, a);
    if let (None, Some(f)) = (k.field, k.semifield) { if let Some(r) = crossing(t, e, p, a, f, &k) { return Some(r) } }
    let mut r = settle(t, e, a, &k, &facts, p);
    let more = if r.is_none() { rewrites(t, e, a) } else { vec![] };
    if !more.is_empty() {
        r = settle(t, e, a, &k, &[&facts[..], &more].concat(), p);
        // nothing was canceled: a side was rewritten
        if let (None, &[x], true) = (&r, &more[..], matches!(t.cx.n(xs[0]), Sort(_))) {
            let ((h, us), vs, q) = (t.cx.spine(xs[1]), t.cx.spine(xs[2]).1, t.cx.quiet(|c| c.infer(x)));
            let ws = t.cx.spine(q).1;
            if let Some(i) = (1..3).find(|&i| us[i] == ws[1] && vs[i] == ws[2] && us[3 - i] == vs[3 - i]) {
                let z = t.cx.above(&[p]);
                let z = t.cx.local(z, a, DATA);
                let m = t.cx.apps(h, &if i == 1 { [a, z, us[2]] } else { [a, us[1], z] });
                let (m, u, one) = (t.cx.bind(Lam, &[z], m), t.cx.sort_of(a), t.cx.sort_of(xs[0]));
                let g = t.cx.call("congrArg", &[u, one], &[a, xs[0], ws[1], ws[2], m, x]);
                r = Some(t.infer(g))
            }
        }
    }
    if let (true, Some(("Eq.mpr" | "Eq.mp", ys))) = (r.is_none(), parts(t, e)) {
        let head = match parts(t, ys[2]) { Some(("id", zs)) if zs.len() == 2 => zs[1], _ => ys[2] };
        if ys.len() == 4 && t.cx.is(head, "Mathlib.Tactic.FieldSimp.eq_eq_cancel_eq") { facts = units(t, head, a); facts.extend(rewrites(t, head, a)); facts.push(ys[3]); r = settle(t, e, a, &k, &facts, p) }
    }
    if r.is_none() && k.field.is_some() && t.cx.is(e, "Mathlib.Tactic.FieldSimp.eq_eq_cancel_eq") {
        let facts = [units(t, e, a), rewrites(t, e, a)].concat();
        t.l.dec.arith.hope = true;
        r = settle(t, p, a, &k, &facts, p);
        t.l.dec.arith.hope = false
    }
    if r.is_none() { t.l.dec.arith.failed.insert((e, p)); if t.cx.is(e, "Mathlib.Tactic.FieldSimp.eq_eq_cancel_eq") { why(t, "field-failed", p, e, &k) } }
    r
}

const RULES: [(&str, &str, &str); 3] = [
    ("fin_arith", "", "fin_le_out fin_le_in fin_lt_out fin_lt_in fin_not_le_out fin_not_lt_out fin_eq_out fin_eq_in fin_ne_out fin_le_out' fin_lt_out' fin_not_le_out' fin_not_lt_out' fin_eq_out' fin_ne_out'"),
    ("nat_arith", "Nat-add_native Nat-mul_rule Nat-sub_native Nat-pow_native", "le_out le_in lt_out lt_in not_le_out not_lt_out mod_is pred_is min_is max_is dvd_out dvd_in not_dvd_out le_out' le_in' lt_out' lt_in' not_le_out' not_lt_out' eq_out' eq_in' ne_out' ne_in' not_le_in' not_lt_in' dvd_out' not_dvd_out'"),
    ("int_arith", "", "int_le_out int_le_in int_lt_out int_lt_in int_not_le_out int_not_lt_out int_eq_out int_eq_in int_ne_out add_is sub_is neg_is nat_mul_is mul_nat_is neg_mul_is mul_neg_is mul_is toNat_is natAbs_is int_min_is int_max_is emod_is ediv_is int_dvd_out int_dvd_in int_not_dvd_out int_le_out' int_le_in' int_lt_out' int_lt_in' int_not_le_out' int_not_lt_out' int_eq_out' int_eq_in' int_ne_out' int_dvd_out' int_not_dvd_out' up_ofNat down_ofNat up_negSucc down_negSucc"),
];
/// The slot of a ruleset.
pub fn ruleset(t: &mut Tr, item: level::ItemId) -> Option<Slot> {
    let c = level::item_const(item).0;
    let r = RULES.iter().find(|r| r.0 == show(c))?;
    let mut list: Vec<String> = r.1.split_whitespace().map(String::from).collect();
    if r.0 == "int_arith" { list.push(t.name(named("nat_arith"), "main")) }
    for x in r.2.split(' ') { if let Some(c) = find(&format!("Arith.{x}")) { list.push(t.name(c, "main")) } }
    let (name, result) = (t.name(item, "main"), t.l.o.univ("0"));
    Some(Slot { name, lean: show(c).into(), kind: "ruleset", levels: vec![], binders: vec![], result, body: Body::Hole, abbrev: false, instance: false, unfolding: list, mutual: 1 })
}
fn mentions(t: &Tr, es: &[E], f: impl Fn(&str) -> bool) -> bool {
    let (mut todo, mut seen) = (es.to_vec(), Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) { continue }
        match t.cx.n(e) { Const(c, _) => if f(show(c)) { return true }, n => { n.map(|x, _| { todo.push(x); x }); } }
    }
    false
}
/// The statement has more in it than omega takes apart.
fn branches(t: &mut Tr, s: Sh) -> bool {
    match t.shape(s) { Shape::Or(..) | Shape::Iff(..) | Shape::Ex(_) => true, Shape::And(a, b) => branches(t, a) || branches(t, b),
        Shape::Not(a) => matches!(t.shape(a), Shape::And(..) | Shape::Not(_)) || branches(t, a), Shape::Pi(d, c) => d.is_none_or(|d| branches(t, d)) || branches(t, c), _ => false }
}
/// The same for a goal, which omega enters.
fn forks(t: &mut Tr, s: Sh) -> bool {
    match t.shape(s) { Shape::Iff(a, b) => branches(t, a) || branches(t, b), Shape::And(a, b) => forks(t, a) || forks(t, b), Shape::Not(a) => branches(t, a),
        Shape::Pi(d, c) => d.is_some_and(|d| branches(t, d)) || forks(t, c), _ => branches(t, s) }
}
/// Some part of the goal speaks of numbers.
fn readable(t: &mut Tr, p: E) -> bool {
    let p = t.view(p);
    if let Pi(..) = t.cx.n(p) { return true }
    match parts(t, p) {
        Some(("And" | "Or" | "Iff" | "Not", xs)) => xs.iter().any(|&x| readable(t, x)),
        Some(("False" | "True" | "Exists", _)) => true,
        Some(("LE.le" | "LT.lt" | "Eq" | "Dvd.dvd", xs)) => ["Nat", "Int", "Fin"].iter().any(|n| t.cx.is(xs[0], n)),
        _ => false,
    }
}
fn orders_fin(t: &Tr, p: E) -> bool {
    let (mut todo, mut seen) = (vec![p], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) { continue }
        if matches!(parts(t, e), Some(("LE.le" | "LT.lt" | "Eq" | "Ne" | "GE.ge" | "GT.gt", xs)) if !xs.is_empty() && t.cx.is(xs[0], "Fin")) { return true }
        if !matches!(t.cx.n(e), Local(..)) { t.cx.n(e).map(|x, _| { todo.push(x); x }); }
    }
    false
}
/// A disjunction as a sum.
fn summed(t: &mut Tr, y: A, s: Sh, q: E) -> Option<A> {
    let Shape::Or(a, b) = t.shape(s) else { return None };
    let xs = t.cx.spine(q).1;
    let mut ps = vec![(a, xs[0]), (b, xs[1])];
    if let Shape::Or(c, d) = t.shape(b) { let ys = t.cx.spine(xs[1]).1; ps.pop(); ps.extend([(c, ys[0]), (d, ys[1])]) }
    let l = ps.iter().map(|&(s, p)| t.form_lev(s, p)).collect::<Vec<_>>().join(", ");
    let mut args = vec![];
    for (i, &(s, p)) in ps.iter().enumerate() { args.push((["{A", "{B", "{C"][i], t.form_ty(s, p))) }
    for (i, &(s, p)) in ps.iter().enumerate() { args.push((["⦃a", "⦃b", "⦃c"][i], crate::dec_elim::mere(t, s, p)?)) }
    let f = t.at(if ps.len() == 2 { "sides" } else { "sides₃" }, &l, &args);
    Some(t.l.o.app(f, y))
}
const GLUE: &str = " Eq.trans Eq.symm Eq.mp Eq.mpr Eq.refl rfl congrArg congr congrFun congrFun' eq_true eq_false of_eq_true of_eq_false id eq_self funext propext implies_congr forall_congr eq_of_heq heq_of_eq HEq.trans HEq.symm HEq.refl HEq.rfl Iff.mp Iff.mpr Iff.intro And.intro And.left And.right Or.inl Or.inr Or.elim Exists.intro False.elim absurd Classical.byContradiction Classical.em Classical.choose_spec not_false True.intro eq_false' eq_false_of_decide eq_true_of_decide ite_congr dite_congr ite_cond_eq_true ite_cond_eq_false dite_cond_eq_true dite_cond_eq_false not_true_eq_false not_false_eq_true and_true true_and and_false false_and or_true true_or or_false false_or and_self or_self iff_self iff_true true_iff iff_false false_iff forall_const implies_true forall_true_iff imp_false Classical.not_not not_not not_and not_or not_exists not_forall Classical.not_forall Classical.not_imp exists_prop and_imp forall_eq exists_eq_left ne_eq eq_comm Bool.false_eq_true eq_iff_iff Iff.of_eq iff_of_eq congrArg₂ congr_arg congr_arg₂ have_congr' have_body_congr' noConfusion_of_Nat Subsingleton.elim lcProof Nat.not_le Nat.not_lt Int.not_le Int.not_lt ge_iff_le gt_iff_lt Decidable.byContradiction Decidable.em exists_and_left exists_and_right ";
/// A law of logic, or of linear arithmetic on ℕ and ℤ: the tactics know it.
fn idle_law(c: Name) -> bool {
    let m = &env().modules[decl(c).module as usize].name;
    const LINEAR: &str = " Nat Int Eq Ne Not Iff And Or True False LE.le LT.lt GE.ge GT.gt HAdd.hAdd HSub.hSub Neg.neg OfNat.ofNat Nat.cast Nat.succ Nat.pred Nat.zero Min.min Max.max Int.toNat Int.natAbs Int.ofNat Int.negSucc Nat.add Nat.sub Nat.le Nat.lt ";
    ["Init.SimpLemmas", "Init.PropLemmas", "Init.ByCases", "Init.Classical", "Init.Grind", "Init.Omega", "Mathlib.Tactic.Push", "Mathlib.Tactic.Simp"].iter().any(|p| m.starts_with(p))
        || show(c).starts_with("Int.Nonneg.") || m == "Init.Core" && decl(c).levels.is_empty() || ["Eq.substr", "Eq.subst", "forall_exists_index", "of_decide_eq_true", "le_of_le_of_eq", "le_of_eq_of_le", "lt_of_lt_of_eq", "lt_of_eq_of_lt"].contains(&show(c))
        || m.starts_with("Init.") && decl(c).levels.is_empty() && env().constants(decl(c).ty).iter().all(|&k| decl(k).instance || LINEAR.contains(&format!(" {} ", show(k))))
}
/// h at xs. A premise that the proof finds for itself is a known fact, or stays a premise.
fn instance(t: &mut Tr, h: E, xs: &[E], known: &[(E, E)]) -> Option<E> {
    let (mut e, mut open, mut last) = (h, vec![], None);
    for &x in xs {
        if t.cx.loose(x) == 0 && fam(t, x) == 0 { e = t.cx.app(e, x); last = None; continue }
        let ty = t.cx.quiet(|c| c.infer(e));
        let Pi(a, b) = t.cx.n(ty) else { return None };
        if let Some(&k) = known.iter().chain(&t.l.dec.arith.classes).find(|k| k.1 == a) { e = t.cx.app(e, k.0); last = None; continue }
        if t.cx.loose(b) > 0 || !t.cx.is_prop(a) { return None }
        let y = t.fresh(ty, a, DATA, &[&[e][..], &open].concat());
        last = last.or(Some((e, open.len())));
        open.push(y);
        e = t.cx.app(e, y)
    }
    if let Const(c, _) = t.cx.n(h) { if env().binders(decl(c).ty).iter().skip(xs.len()).any(|b| b.1 != Bi::Explicit) { return None } }
    if let Some((f, n)) = last { if !matches!(t.cx.n(h), Const(c, _) if env().binders(decl(c).ty).iter().skip(t.cx.spine(f).1.len()).any(|b| b.1 != Bi::Explicit)) { e = f; open.truncate(n) } }
    Some(t.cx.bind(Lam, &open, e))
}
/// The lemmas that a proof by grind applies: whole where they name no variable of the proof.
fn lemmas(t: &mut Tr, e: E, witnesses: &[E], known: &[(E, E)]) -> Vec<Result<E, E>> {
    let (mut r, mut next, mut seen) = (vec![], vec![(e, 0u32)], Set::default());
    while let Some((e, taken)) = next.pop() {
        if !seen.insert(e) { continue }
        struct Todo<'a>(&'a mut Vec<(E, u32)>, u32);
        impl Todo<'_> { fn push(&mut self, e: E) { self.0.push((e, self.1)) } fn extend(&mut self, es: Vec<E>) { for e in es { self.push(e) } } }
        let mut todo = Todo(&mut next, taken);
        let (h, xs) = t.cx.spine(e);
        if let Const(c, _) = t.cx.n(h) {
            let s = show(c);
            if aux(c) { let o = opened(t, e); todo.push(o); continue }
            let last = s.rsplit('.').next().unwrap();
            // a structure that the proof takes apart has its fields
            if let Some((i, ind)) = s.strip_suffix(".casesOn").and_then(find).and_then(|i| if let Kind::Ind(d) = &decl(i).kind { Some((i, d)) } else { None }).filter(|x| x.1.structure_like()) {
                if let (Some(&x), Some(&m), Kind::Ctor { fields, .. }) = (xs.get(ind.params + 1), xs.get(ind.params + 2), &decl(ind.ctors[0]).kind) { if t.cx.loose(x) == 0 && !t.cx.is_proof(x) {
                    let (mut b, mut ys) = (m, vec![]);
                    while let (Lam(_, r), true) = (t.cx.n(b), ys.len() < *fields) { ys.push(t.cx.mk(Proj(i, ys.len() as u32, x))); b = r }
                    let b = t.cx.inst(b, &ys);
                    todo.push(b);
                    continue
                } }
            }
            if last.starts_with("_simp_") { if let Kind::Thm(v) = decl(c).kind { let ls = if let Const(_, ls) = t.cx.n(h) { t.cx.ls(ls) } else { vec![] }; let v = t.cx.import(v, &decl(c).levels, &ls); let o = t.cx.beta(v, &xs); todo.push(o); continue } }
            if matches!(decl(c).kind, Kind::Thm(_)) && FAMILY[c as usize] == 0 && !decl(c).instance && !GLUE.contains(&format!(" {s} ")) && !s.starts_with("Lean.") && !last.starts_with("congr_simp") && !last.starts_with("hcongr") && !idle_law(c) {
                let x = instance(t, h, &xs, known).ok_or(h);
                if !r.contains(&x) { r.push(x) }
                if x == Ok(e) { continue }
            }
            todo.extend(xs)
        } else if matches!(t.cx.n(h), Local(_, _, tag) if tag > 1) && !xs.is_empty() {
            if let Some(x) = instance(t, h, &xs, known) { if !r.contains(&Ok(x)) { r.push(Ok(x)) } }
            todo.extend(xs)
        } else if let Some((b, k)) = if let Lam(d, b) = t.cx.n(e) { (0..witnesses.len()).find(|&k| taken >> k & 1 == 0 && t.cx.local_type(witnesses[k]) == d).map(|k| (b, k)) } else { None } {
            let b = t.cx.inst(b, &[witnesses[k]]); todo.1 |= 1 << k; todo.push(b)
        } else if xs.is_empty() { if !matches!(t.cx.n(e), Local(..)) { t.cx.n(e).map(|x, _| { todo.push(x); x }); } } else { todo.push(h); todo.extend(xs) }
    }
    r
}
/// What omega or grind has proved, by antt's tactics of these names.
fn auto(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    if fam(t, e) & (OMEGA | GRIND) == 0 { return None }
    let (f, xs) = parts(t, e)?;
    let (mut body, mut bound) = (e, None);
    match (f, xs.len()) {
        ("Decidable.byContradiction", 3) | ("Classical.byContradiction", 2) => {
            let side = *xs.last().unwrap();
            let Lam(d, b) = t.cx.n(side) else { return None };
            let x = t.fresh(side, d, proof_tag(EL), &[e, p]);
            (body, bound) = (t.cx.inst(b, &[x]), Some(x))
        }
        _ => {}
    }
    let (h, mut args) = t.cx.spine(body);
    let Const(mut c, _) = t.cx.n(h) else { return None };
    // the tactic's own theorem, met from inside: once, at its outermost term
    let own = level::item_const(t.l.item).0;
    let of_data = |c: Name| { let s = show(c).rsplit_once('.').map_or("", |x| x.0); find(s).or_else(|| find(s.split_once(".0.")?.1)).is_some_and(|d| !matches!(decl(d).kind, Kind::Thm(_))) };
    let within = !aux(c) && aux(own) && !std::mem::replace(&mut t.l.dec.arith.entered, true);
    // a theorem's own call is tried where it stands: here only what can be foreseen
    if within && !of_data(own) { t.l.dec.arith.strict = 1 }
    if within {
        (c, body, bound, args) = (own, e, None, vec![]);
        let (mut todo, mut seen) = (vec![e], Set::default());
        while let Some(x) = todo.pop() {
            if t.cx.level(x) == 0 || !seen.insert(x) { continue }
            match t.cx.n(x) { Local(_, _, tag) => if tag > 1 { args.push(x) }, n => { n.map(|y, _| { todo.push(y); y }); } }
        }
        args.sort();
    } else if !aux(c) {
        // omega's term as it stands, with no theorem of its own
        let Some(h) = bound.filter(|_| f == "Decidable.byContradiction" && fam(t, body) & (OMEGA | GRIND) == OMEGA && mentions(t, &[body], |s| s == "Lean.Omega.Constraint.not_sat'_of_isImpossible")) else { return None };
        let (mut facts, mut todo, mut seen) = (vec![], vec![body], Set::default());
        while let Some(x) = todo.pop() {
            if t.cx.level(x) == 0 || !seen.insert(x) { continue }
            match t.cx.n(x) { Local(_, ty, tag) => if tag > 1 && x != h && t.cx.is_prop(ty) { let q = t.cx.head_beta(ty); facts.push((x, q)) }, n => { n.map(|y, _| { todo.push(y); y }); } }
        }
        facts.sort();
        facts.retain(|f| readable(t, f.1));
        let g = if readable(t, p) { p } else { xs[0] };
        return if may(t, 3) && (may(t, 6) || !mentions(t, &[g], |s| s == "Int")) { counted(t, e, &facts, g, None, 99) } else { None }
    }
    let said = t.cx.quiet(|c| c.infer(e));
    let said = t.cx.head_beta(said);
    let p = if !readable(t, p) && readable(t, said) { said } else { p };
    let (ty, by) = (t.cx.quiet(|c| c.infer(body)), inner(c).0);
    let omega = t.cx.is(ty, "False") && by & GRIND == 0;
    let proof = opened(t, body);
    let proof = if omega { proof } else { unnest(t, proof, &mut Map::default()) };
    if !omega {
        let mut b = proof;
        while let Lam(_, r) = t.cx.n(b) { b = r }
        if by & GRIND == 0 || !parts(t, b).is_some_and(|f| f.0 == "Classical.byContradiction" || f.0.starts_with("Lean.Grind.") || f.0 == "id" || f.0 == "Eq.mp") { return None }
    }
    let mut facts: Vec<(E, E)> = vec![];
    for &a in &args { if Some(a) != bound && t.cx.is_proof(a) { let q = t.cx.quiet(|c| c.infer(a)); let q = t.cx.head_beta(q); if t.cx.head_const(q).is_some_and(|c| decl(c).class) { t.l.dec.arith.classes.push((a, q)) } else { facts.push((a, q)) } } }
    let all: Vec<E> = facts.iter().map(|f| f.1).chain([p]).collect();
    let numbers = omega || by & OMEGA != 0 || counts(t, &all);
    if numbers && !may(t, 3) { return None }
    t.l.dec.arith.steps = 0;
    if !omega { for (x, q) in std::mem::take(&mut facts) { if t.cx.is(q, "And") && t.cx.spine(q).1.iter().any(|&y| matches!(t.cx.n(y), Pi(..))) { conjuncts(t, x, q, &mut facts) } else { facts.push((x, q)) } } }
    if !omega { return ground(t, e, proof, p, facts, bound, numbers, vec![]) }
    let s = t.shape_of(p, Style::Native, false);
    let shapes: Vec<Sh> = facts.iter().map(|f| t.shape_of(f.1, Style::Native, false)).collect();
    let numeric = readable(t, p);
    let ors = |t: &mut Tr, s: Sh| -> u32 { let (mut s, mut n) = (s, 1); while let Shape::Or(a, b) = t.shape(s) { if branches(t, a) { return 9 } s = b; n += 1 } if branches(t, s) { 9 } else { n } };
    let cases = if numeric { ors(t, s) } else { 1 };
    let simple = (cases == 1 || !forks(t, s)) && shapes.iter().all(|&s| ors(t, s) <= 3);
    if !simple || t.site(e, "omega").is_none() {
        let ls: Vec<Result<E, E>> = lemmas(t, proof, &[], &[]).into_iter().filter(|l| matches!(l, Ok(x) if parts(t, *x).is_some_and(|f| f.0.starts_with("Fin.")))).collect();
        if let Some(r) = by_cases(t, e, "omega", p, &facts, &ls, bound, true) { return Some(r) }
    }
    let (key, tactic) = match if simple { t.site(e, "omega") } else { None } { Some(k) => (k, "omega"), None => (t.site(e, "omega-grind")?, "grind") };
    let ls: Vec<Result<E, E>> = lemmas(t, proof, &[], &[]).into_iter().filter(|l| matches!(l, Ok(x) if parts(t, *x).is_some_and(|f| f.0.starts_with("Fin.")))).collect();
    let mut r = tactic_call(t, tactic, p, &facts, &ls, bound, true);
    if !numeric { let l = t.form_lev(s, p); r = t.l.o.call("absurd", &l, &[r]) }
    log(t, if tactic == "omega" { "omega" } else { "omega-grind" });
    Some((t.mark(key, r), s, p))
}
/// The facts and the goal's denial are taken apart into cases of atoms, and the tactic refutes each.
fn by_cases(t: &mut Tr, site: E, tactic: &str, p: E, facts: &[(E, E)], ls: &[Result<E, E>], bound: Option<E>, numbers: bool) -> Option<(A, Sh, E)> {
    let general = |t: &mut Tr, q: E| !t.l.dec.arith.opaque && matches!(t.cx.n(q), Pi(a, b) if t.cx.loose(b) > 0 || !t.cx.is_prop(a)) || t.cx.is(q, "Eq") && (!t.l.dec.arith.opaque || readable(t, q)) && matches!(formula(t, &mut vec![], q), Fm::Atom(_));
    let (open, ground): (Vec<(E, E)>, Vec<(E, E)>) = facts.iter().filter(|f| bound.is_none_or(|b| !names_local(t, &Leaf::One(f.0), b))).copied().collect::<Vec<_>>().into_iter().partition(|f| general(t, f.1));
    let mut atoms = vec![];
    if ground.iter().map(|f| f.1).chain([p]).fold(true, |a, q| matches!(formula(t, &mut atoms, q), Fm::Atom(_) | Fm::No) && a) && (tactic == "omega" || tactic == "grind" && t.site(site, "grind").is_some()) || atoms.len() > 24 { return None }
    let rule = match tactic { "omega" => "omega-cases", "grind" => "grind-cases", _ => "congruence" };
    let key = t.site(site, rule)?;
    let all = ground.iter().copied().rev().reduce(|(y, q), (x, p)| (con(t, "TrBase.both", &[p, q, x, y]), con(t, "And", &[p, q])));
    let whole = ground.iter().fold(p, |a, f| con(t, "And", &[f.1, a]));
    t.l.dec.arith.types = if tactic == "omega" { vec![] } else { atoms.iter().filter_map(|&a| match parts(t, a) { Some(("Eq", xs)) => Some(xs[0]), _ => None }).collect() };
    let r = tactic_call(t, if tactic == "omega" { "omega" } else { "grind!" }, whole, &open, ls, bound, numbers);
    let (g, atom) = (t.val(p), t.l.o.global("atomₛ", ""));
    let q = t.l.o.raw("creify $g", &[atom]);
    let f = match all { Some((x, h)) => { let (c, x) = (t.val(h), t.check(x, h, EL)); let f = t.at("by_cases_on", "", &[("{H", c), ("{G", g)]); t.l.o.app(f, x) } None => t.at("by_denial", "", &[("{G", g)]) };
    let r = t.l.o.apps(f, &[q, r]);
    log(t, rule);
    Some((t.mark(key, r), EL, p))
}
fn tactic_call(t: &mut Tr, tactic: &str, p: E, facts: &[(E, E)], ls: &[Result<E, E>], bound: Option<E>, numbers: bool) -> A {
    let (mut entries, none): (Vec<A>, _) = (vec![], t.cx.levels(&[]));
    let all: Vec<E> = facts.iter().map(|f| f.1).chain([p]).chain(ls.iter().flatten().copied()).collect();
    if numbers { let n = named(if may(t, 6) && mentions(t, &all, |s| s == "Int") { "int_arith" } else { "nat_arith" }); let u = level::resolve(&mut t.cx, n, none); entries.push(t.global(&u, "main")) }
    if numbers && all.iter().any(|&q| orders_fin(t, q)) { let u = level::resolve(&mut t.cx, named("fin_arith"), none); entries.push(t.global(&u, "main")) }
    if tactic.starts_with("grind") { entries.push(t.l.o.global(if tactic == "grind" { "connectives" } else { "atoms" }, "")) }
    for a in std::mem::take(&mut t.l.dec.arith.types) { let ys = [t.l.o.global("out_eq", ""), t.ty(a), t.code(a)]; let y = t.l.o.raw("i$g {A = $,} ⦃c = $⦄", &ys); if !entries.contains(&y) { entries.push(y) } }
    let tactic = tactic.trim_end_matches('!');
    for &l in ls { match l {
        Ok(x) => if bound.is_none_or(|b| !names_local(t, &Leaf::One(x), b)) { let x = t.infer(x).0; entries.push(x) },
        Err(h) => { let Const(c, ls) = t.cx.n(h) else { unreachable!() }; let u = t.use_sig(c, ls).0; let g = t.global(&u, "main"); if !entries.contains(&g) { entries.push(g) } }
    } }
    for &(x, q) in facts {
        let mut s = t.shape_of(q, Style::Native, false);
        // a listed denial would count as a rule
        if let (Shape::Not(_), "omega") = (t.shape(s), tactic) { let v = t.view(q); let r = t.cx.spine(v).1[0]; if !matches!(parts(t, r), Some(("Eq", ys)) if t.cx.is(ys[0], "Nat")) { s = EL } }
        let y = t.check(x, q, s);
        let y = if tactic == "omega" { summed(t, y, s, q).unwrap_or(y) } else { y };
        let y = if tactic == "omega" && nested(t, q) { let y = if t.l.o.inferable(y) { y } else { let u = t.form_ty(s, q); t.l.o.mk(AN::Ann(u, y)) }; let g = t.l.o.global("nat_ops", ""); t.l.o.raw("isimp $g at $", &[g, y]) } else { y };
        let y = if t.l.o.inferable(y) { y } else { let u = t.form_ty(s, q); t.l.o.mk(AN::Ann(u, y)) };
        if !entries.contains(&y) { entries.push(y) }
    }
    let holes: Vec<&str> = entries.iter().map(|&x| if matches!(t.l.o.n(x), AN::Global(..)) { "$g" } else { "$," }).collect();
    let text = if holes == ["$g"] { format!("c{tactic} only $g") } else { format!("c{tactic} only ({})", holes.join(", ")) };
    let r = t.l.o.raw(&text, &entries);
    if tactic == "omega" && nested(t, p) { let g = t.l.o.global("nat_ops", ""); t.l.o.raw("csimp $g $", &[g, r]) } else { r }
}
/// A product on ℕ with a sum or a product in a factor: omega multiplies out the native operations alone.
fn nested(t: &Tr, p: E) -> bool {
    let (mut todo, mut seen) = (vec![p], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) { continue }
        let Some((f, xs)) = parts(t, e) else { continue };
        if f == "HMul.hMul" && xs.len() == 6 && t.cx.is(xs[0], "Nat") && xs[4..].iter().all(|&x| numeral(t, x).is_none()) && xs[4..].iter().any(|&x| t.cx.is(x, "HMul.hMul") || t.cx.is(x, "HAdd.hAdd")) { return true }
        if ["HMul.hMul", "HAdd.hAdd", "HSub.hSub", "LE.le", "LT.lt", "Eq", "Not", "And", "Or", "Iff", "GE.ge", "GT.gt", "Ne"].contains(&f) { todo.extend(xs) }
    }
    false
}
/// Without grind's marks on proofs and decisions inside terms.
fn unnest(t: &mut Tr, e: E, seen: &mut Map<E, E>) -> E {
    if fam(t, e) & GRIND == 0 || matches!(t.cx.n(e), Local(..)) { return e }
    if let Some(&r) = seen.get(&e) { return r }
    deep();
    let r = match parts(t, e) {
        Some(("Lean.Grind.nestedProof" | "Lean.Grind.nestedDecidable", xs)) if xs.len() == 2 => unnest(t, xs[1], seen),
        _ => { let n = t.cx.n(e); let mut xs = vec![]; n.map(|x, _| { xs.push(x); x }); let ys: Vec<E> = xs.iter().map(|&x| unnest(t, x, seen)).collect(); let mut k = 0; let m = n.map(|_, _| { k += 1; ys[k - 1] }); t.cx.remk(e, m) }
    };
    seen.insert(e, r);
    r
}
fn replaced(t: &mut Tr, e: E, x: E, y: E, seen: &mut Map<E, E>) -> E {
    if e == x { return y }
    if t.cx.level(e) < t.cx.level(x) || matches!(t.cx.n(e), Local(..)) { return e }
    if let Some(&r) = seen.get(&e) { return r }
    deep();
    let n = t.cx.n(e); let mut xs = vec![]; n.map(|x, _| { xs.push(x); x });
    let ys: Vec<E> = xs.iter().map(|&z| replaced(t, z, x, y, seen)).collect();
    let mut k = 0; let m = n.map(|_, _| { k += 1; ys[k - 1] });
    let r = t.cx.remk(e, m);
    seen.insert(e, r);
    r
}
/// What the equations among the atoms say of the other atoms.
fn by_equations(t: &mut Tr, atoms: &[E]) -> Vec<E> {
    let mut r = vec![];
    for &q in atoms {
        let Some(("Eq", xs)) = parts(t, q) else { continue };
        let Const(_, ls) = t.cx.n(t.cx.head(q)) else { continue };
        let ls = t.cx.ls(ls);
        if alike(t, xs[1], xs[2], 1000) { let (x, z) = (t.cx.call("Eq.refl", &ls, &xs[..2]), t.cx.lzero()); r.push(if xs[1] == xs[2] { x } else { t.cx.call("id", &[z], &[q, x]) }); continue }
        let h = t.cx.head(q);
        let back = t.cx.apps(h, &[xs[0], xs[2], xs[1]]);
        if q < back && atoms.contains(&back) { r.push(t.cx.call("eq_comm", &ls, &xs)) }
        for &a in atoms { for (x, y, flip) in [(xs[1], xs[2], false), (xs[2], xs[1], true)] {
            let b = replaced(t, a, x, y, &mut Map::default());
            if a == q || a == back || b == a { continue }
            if !(atoms.contains(&b) || matches!(parts(t, b), Some(("Eq", zs)) if zs[1] == zs[2]) || atoms.iter().any(|&c| c != a && t.cx.head_const(c) == t.cx.head_const(b) && alike(t, c, b, 600))) { continue }
            let l = t.cx.above(&[a, q]);
            let z = t.cx.local(l, xs[0], 0);
            // the motive takes x to a and y to b; the other way round it is read off b
            let m = if flip { let (c, d) = (replaced(t, a, x, z, &mut Map::default()), ()); let _ = d; c } else { replaced(t, a, x, z, &mut Map::default()) };
            let m = t.cx.bind(Lam, &[z], m);
            if !sound(t, m) { continue }
            let e = t.cx.call("leibniz", &ls, &[xs[0], m, xs[1], xs[2]]);
            if !r.contains(&e) { r.push(e) }
        } }
    }
    r
}
/// An application of a lemma of extensionality that proves p, without its last argument.
fn extensional(t: &mut Tr, proof: E, p: E, witnesses: &[E]) -> Option<E> {
    let witnesses = witnesses.get(1..).unwrap_or(&[]);
    let (mut todo, mut seen) = (vec![proof], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) { continue }
        if let Lam(d, b) = t.cx.n(e) { if let Some(&w) = witnesses.iter().find(|&&w| t.cx.local_type(w) == d) { let b = t.cx.inst(b, &[w]); todo.push(b); continue } }
        if let Some((f, xs)) = parts(t, e) {
            let last = f.rsplit('.').next().unwrap();
            if last == "ext" || last == "funext" || last == "ext'" {
                let h = t.cx.head(e);
                let Const(c, _) = t.cx.n(h) else { unreachable!() };
                let k = env().binders(decl(c).ty).iter().take_while(|b| b.1 != Bi::Explicit).count();
                if xs.len() >= k && xs[..k].iter().all(|&x| t.cx.loose(x) == 0) {
                    let g = t.cx.apps(h, &xs[..k]);
                    let ty = t.cx.quiet(|c| c.infer(g));
                    if let Pi(d, r) = t.cx.n(ty) { if t.cx.loose(r) == 0 && matches!(t.cx.n(d), Pi(..)) && t.cx.is(r, "Eq") && alike(t, r, p, 20_000) { return Some(g) } }
                }
            }
        }
        if !matches!(t.cx.n(e), Local(..)) { t.cx.n(e).map(|x, _| { todo.push(x); x }); }
    }
    None
}
/// p is a definition that the proof unfolds, and that quantifies.
fn unfolded(t: &mut Tr, proof: E, p: E) -> Option<E> {
    deep();
    let (h, xs) = t.cx.spine(p);
    let Const(c, ls) = t.cx.n(h) else { return None };
    if !matches!(decl(c).kind, Kind::Def(..)) || decl(c).proj.is_some() || ["Not", "Ne"].contains(&show(c)) { return None }
    let (a, b) = (format!("{}.eq_1", show(c)), format!("{}.eq_def", show(c)));
    if !marked(decl(c)) && show(c) != "Function.Injective" && !mentions(t, &[proof], |s| s == a || s == b) { return None }
    let v = t.cx.quiet(|x| x.const_value(c, ls))?;
    let q = t.cx.beta(v, &xs);
    if matches!(t.cx.n(q), Pi(_, r) if t.cx.loose(r) > 0) { Some(q) } else { unfolded(t, proof, q) }
}
/// To prove p, a variable is introduced.
fn binds(t: &mut Tr, proof: E, p: E, w: &[E]) -> bool {
    deep();
    match (t.cx.n(p), parts(t, p)) {
        (Pi(_, r), _) => t.cx.loose(r) > 0 || binds(t, proof, r, w),
        (_, Some(("And" | "Iff", xs))) => xs.iter().any(|&x| binds(t, proof, x, w)),
        (_, Some(("Eq", _))) => extensional(t, proof, p, w).is_some(),
        _ => unfolded(t, proof, p).is_some(),
    }
}
fn counts(t: &Tr, es: &[E]) -> bool {
    let (mut todo, mut seen) = (es.to_vec(), Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) { continue }
        if matches!(parts(t, e), Some(("LE.le" | "LT.lt" | "GE.ge" | "GT.gt" | "HAdd.hAdd" | "HSub.hSub" | "HMul.hMul", xs)) if !xs.is_empty() && ["Nat", "Int", "Fin"].iter().any(|n| t.cx.is(xs[0], n))) { return true }
        if !matches!(t.cx.n(e), Local(..)) { t.cx.n(e).map(|x, _| { todo.push(x); x }); }
    }
    false
}
/// The laws by which grind has sorted the arguments of an operation.
fn operations(t: &mut Tr, proof: E) -> Vec<E> {
    let (mut r, mut todo, mut seen) = (vec![], vec![proof], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) || fam(t, e) & GRIND == 0 { continue }
        if let Some((f, xs)) = parts(t, e) { if f.starts_with("Lean.Grind.AC.") { for x in xs { if t.cx.loose(x) == 0 && fam(t, x) == 0 {
            let q = t.cx.quiet(|c| c.infer(x));
            let law = match parts(t, q) { Some(("Std.Associative", _)) => "Std.Associative.assoc", Some(("Std.Commutative", _)) => "Std.Commutative.comm", Some(("Std.IdempotentOp", _)) => "Std.IdempotentOp.idempotent", _ => continue };
            let (h, ys) = t.cx.spine(q);
            let Const(_, us) = t.cx.n(h) else { continue };
            let us = t.cx.ls(us);
            let y = t.cx.call(law, &us, &[ys[0], ys[1], x]);
            if !r.contains(&y) { r.push(y) }
        } } } }
        t.cx.n(e).map(|x, _| { todo.push(x); x });
    }
    r
}
/// The sides differ in one place, and there a solver proves them equal.
fn inside(t: &mut Tr, proof: E, p: E, facts: &[(E, E)]) -> Option<(A, Sh, E)> {
    let ("Eq", xs) = parts(t, p)? else { return None };
    let (mut a, mut b) = (xs[1], xs[2]);
    loop {
        let ((f, us), (g, vs)) = (t.cx.spine(a), t.cx.spine(b));
        let differ: Vec<usize> = (0..us.len().min(vs.len())).filter(|&i| us[i] != vs[i]).collect();
        if f != g || us.len() != vs.len() || differ.len() != 1 { return None }
        (a, b) = (us[differ[0]], vs[differ[0]]);
        let ty = t.cx.quiet(|c| c.infer(a));
        let u = t.cx.sort_of(ty);
        if t.cx.is_zero(u) { return None }
        let q = t.cx.call("Eq", &[u], &[ty, a, b]);
        let with = |t: &mut Tr| { let (k, mut rd) = (known(t, ty, &[q, proof]), reader(ty, false, true, true)); let fs: Vec<E> = facts.iter().filter(|f| rd.claim(t, f.1).is_some()).map(|f| f.0).collect(); if fs.is_empty() || fs.len() > 8 || !may(t, 2) { None } else { settle(t, q, ty, &k, &fs, q) } };
        let Some((x, s1, q1)) = ring(t, proof, q).or_else(|| abel(t, proof, q)).or_else(|| with(t)) else { continue };
        let path = t.sh(Shape::Path);
        let x = t.coerce(x, s1, q1, path, q);
        let l = t.cx.above(&[p]);
        let z = t.cx.local(l, ty, DATA);
        let m = replaced(t, xs[1], a, z, &mut Map::default());
        let m = t.cx.bind(Lam, &[z], m);
        if t.cx.beta(m, &[b]) != xs[2] || !sound(t, m) { return None }
        let v = t.cx.sort_of(xs[0]);
        let g = t.cx.call("congrArg", &[u, v], &[ty, xs[0], a, b, m]);
        let (f, sh, _) = t.infer(g);
        let Shape::Pi(_, c) = t.shape(sh) else { return None };
        return Some((t.l.o.app(f, x), c, p))
    }
}
/// A statement of existence, at terms that are at hand.
fn witnessed(t: &mut Tr, site: E, facts: &[(E, E)], within: &[E], p: E, left: &mut u32, bare: &[E]) -> Option<(A, Sh, E)> {
    *left = left.checked_sub(1)?;
    let part = |t: &mut Tr, g: E, x: (A, Sh, E)| { let (f, sh, ty) = t.infer(g); let (Shape::Pi(Some(d), c), Pi(dom, r)) = (t.shape(sh), t.cx.n(ty)) else { return None }; let x = t.coerce(x.0, x.1, x.2, d, dom); Some((t.l.o.app(f, x), c, r)) };
    match parts(t, p) {
        Some(("Exists", xs)) => {
            let Const(_, us) = t.cx.n(t.cx.head(p)) else { unreachable!() };
            let us = t.cx.ls(us);
            for w in terms_of(t, within, xs[0]) {
                let q = t.cx.beta(xs[1], &[w]);
                if let Some(x) = witnessed(t, site, facts, within, q, left, bare) { let g = t.cx.call("Exists.intro", &us, &[xs[0], xs[1], w]); return part(t, g, x) }
            }
            None
        }
        Some(("And", xs)) if mentions(t, &xs, |s| s == "Exists") => {
            let (x, y) = (witnessed(t, site, facts, within, xs[0], left, bare)?, witnessed(t, site, facts, within, xs[1], left, bare)?);
            let s = t.shape_of(p, Style::Native, false);
            let Shape::And(a, b) = t.shape(s) else { return None };
            let r = [t.coerce(x.0, x.1, x.2, a, xs[0]), t.coerce(y.0, y.1, y.2, b, xs[1])];
            Some((t.l.o.tuple(&r), s, p))
        }
        _ => {
            if let Some(f) = facts.iter().find(|f| f.1 == p) { let s = t.shape_of(p, Style::Native, false); return Some((t.check(f.0, p, s), s, p)) }
            let mut full = facts.to_vec();
            if !bare.is_empty() { saturate(t, &mut full, bare, p, &[]); }
            let facts = &full[..];
            tautology(t, p, facts, p, true).or_else(|| { let fs = congruent(t, facts, p)?; by_cases(t, p, "few", p, &fs, &[], None, false) })
        }
    }
}
/// x says that f is injective: that, at the arguments which f has in the statements.
fn injections(t: &mut Tr, x: E, f: E, es: &[E]) -> Vec<E> {
    let (mut at, mut todo, mut seen) = (vec![], es.to_vec(), Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) || matches!(t.cx.n(e), Local(..)) { continue }
        if let App(g, a) = t.cx.n(e) { if g == f && t.cx.loose(a) == 0 && !at.contains(&a) { at.push(a) } }
        t.cx.n(e).map(|y, _| { todo.push(y); y });
    }
    let ty = t.cx.quiet(|c| c.infer(x));
    let Some(q) = unfolded(t, x, ty).filter(|_| at.len() <= 4) else { return vec![] };
    let z = t.cx.lzero();
    let x = t.cx.call("id", &[z], &[q, x]);
    let mut r = vec![];
    for (i, &a) in at.iter().enumerate() { for &b in &at[i + 1..] { r.push(t.cx.apps(x, &[a, b])) } }
    r
}
/// e as an instance of the pattern, whose variables below depth are sought.
fn fits(t: &Tr, pat: E, e: E, at: &mut Vec<Option<E>>) -> bool {
    if t.cx.loose(pat) == 0 { return true }
    match (t.cx.n(pat), t.cx.n(e)) {
        (Var(k), _) => { let n = at.len(); (k as usize) < n && t.cx.loose(e) == 0 && *at[n - 1 - k as usize].get_or_insert(e) == e }
        (App(..), App(..)) => { let ((f, xs), (g, ys)) = (t.cx.spine(pat), t.cx.spine(e));
            let bs = if let Const(c, _) = t.cx.n(f) { env().binders(decl(c).ty) } else { vec![] };
            xs.len() == ys.len() && (t.cx.head_const(f).is_some() && t.cx.head_const(f) == t.cx.head_const(g) || t.cx.head_const(f).is_none() && fits(t, f, g, at))
                && xs.iter().zip(&ys).enumerate().all(|(i, (&x, &y))| { let was = at.clone(); fits(t, x, y, at) || bs.get(i).is_some_and(|b| b.1 == Bi::Inst) && { *at = was; true } }) }
        (Proj(_, i, x), Proj(_, j, y)) => i == j && fits(t, x, y, at),
        _ => false,
    }
}
/// One round of instances: of the lemmas at what fits their left sides, of the general facts at the terms in sight.
fn saturate(t: &mut Tr, facts: &mut Vec<(E, E)>, bare: &[E], p: E, witnesses: &[E]) -> bool {
    if t.l.dec.arith.spent > FUEL { return false }
    let (mut atoms, had) = (vec![], facts.len());
    for q in facts.iter().map(|f| f.1).chain([p]).collect::<Vec<_>>() { formula(t, &mut atoms, q); }
    let (mut terms, mut todo, mut seen) = (vec![], atoms.iter().copied().filter(|&a| !matches!(t.cx.n(a), Pi(..))).collect::<Vec<_>>(), Set::default());
    while let (Some(e), true) = (todo.pop(), terms.len() < 300) { if seen.insert(e) && matches!(t.cx.n(e), App(..)) && t.cx.loose(e) == 0 { terms.push(e); todo.extend(t.cx.spine(e).1) } }
    let add = |t: &mut Tr, facts: &mut Vec<(E, E)>, x: E| { let q = t.cx.quiet(|c| c.infer(x)); let q = t.cx.head_beta(q); if facts.len() < had + 40 && !facts.iter().any(|f| f.1 == q) { facts.push((x, q)) } };
    for &h in bare {
        let Const(c, ls) = t.cx.n(h) else { continue };
        let (mut ty, mut n) = (t.cx.const_type(c, ls), 0);
        while let Pi(_, b) = t.cx.n(ty) { ty = b; n += 1 }
        let pat = match parts(t, ty) { Some(("Iff", xs)) => xs[0], Some(("Eq", xs)) => xs[1], Some(("Not", xs)) => xs[0], _ => ty };
        for &e in &terms {
            let mut at = vec![None; n];
            if t.cx.head_const(e) != t.cx.head_const(pat) || !fits(t, pat, e, &mut at) { continue }
            // what the left side does not show is a premise, or an instance at hand
            let hole = con(t, "Lean.Grind.em", &[]);
            let xs: Vec<E> = at.iter().map(|x| x.unwrap_or(hole)).collect();
            let Some(x) = attempt(|| { let x = instance(t, h, &xs, &facts.clone())?; sound(t, x).then_some(x) }).ok().flatten() else { continue };
            add(t, facts, x)
        }
    }
    let within: Vec<E> = atoms.iter().chain(witnesses).copied().collect();
    for &a in &atoms { match (t.cx.n(a), parts(t, a)) {
        (_, Some(("Exists", xs))) if !t.cx.is_prop(xs[0]) => {
            let Const(_, us) = t.cx.n(t.cx.head(a)) else { continue };
            let us = t.cx.ls(us);
            for w in terms_of(t, &within, xs[0]).into_iter().take(3) {
                let x = t.cx.call("Exists.intro", &us, &[xs[0], xs[1], w]);
                let q = t.cx.beta(xs[1], &[w]);
                let q = t.cx.mk(Pi(q, a));
                if !facts.iter().any(|f| f.1 == q) { facts.push((x, q)) }
            }
        }
        (_, Some(("LE.le" | "HasSubset.Subset", xs))) if t.cx.is(xs[0], "Set") => {
            let u = t.cx.quiet(|c| c.whnf(a));
            let Pi(d, b) = t.cx.n(u) else { continue };
            for w in terms_of(t, &within, d).into_iter().take(3) {
                let (h, z) = (t.fresh(a, a, DATA, &[a, w]), t.cx.lzero());
                let (x, r) = (t.cx.call("id", &[z], &[u, h, w]), t.cx.inst(b, &[w]));
                let (x, q) = (t.cx.bind(Lam, &[h], x), t.cx.mk(Pi(a, r)));
                if !facts.iter().any(|f| f.1 == q) { facts.push((x, q)) }
            }
        }
        (Pi(d, b), _) if !t.cx.is_prop(d) && !facts.iter().any(|f| f.1 == a) => for w in terms_of(t, &within, d).into_iter().take(3) {
            let h = t.fresh(a, a, DATA, &[a, w]);
            let (x, r) = (t.cx.app(h, w), t.cx.inst(b, &[w]));
            let (x, r) = (t.cx.bind(Lam, &[h], x), t.cx.head_beta(r));
            let q = t.cx.mk(Pi(a, r));
            if !facts.iter().any(|f| f.1 == q) { facts.push((x, q)) }
        },
        _ => {}
    } }
    for (x, q) in facts[..had].to_vec() {
        let mut ways = vec![(q, vec![])];
        while let Some((ty, xs)) = ways.pop() {
            match t.cx.n(ty) {
                Pi(a, b) if !t.cx.is_prop(a) && xs.len() < 6 => for w in terms_of(t, &within, a).into_iter().take(4) { let b = t.cx.inst(b, &[w]); ways.push((t.cx.head_beta(b), [&xs[..], &[w]].concat())) },
                Pi(_, b) if t.cx.loose(b) == 0 && !xs.is_empty() && matches!(t.cx.n(b), Pi(..)) => { let hole = con(t, "Lean.Grind.em", &[]); ways.push((b, [&xs[..], &[hole]].concat())) }
                _ => if !xs.is_empty() { let z = t.cx.lzero(); let h = t.cx.call("id", &[z], &[q, x]); if let Some(y) = instance(t, h, &xs, &facts.clone()) { add(t, facts, y) } },
            }
        }
    }
    facts.len() > had
}
/// A few closed terms of the type a, the smallest first.
fn terms_of(t: &mut Tr, es: &[E], a: E) -> Vec<E> {
    let (mut r, mut todo, mut seen) = (vec![], es.to_vec(), Set::default());
    while let (Some(e), true) = (todo.pop(), seen.len() < 3000) {
        if !seen.insert(e) { continue }
        match t.cx.n(e) {
            Local(_, ty, _) => if ty == a { r.insert(0, e) },
            App(..) => { if t.cx.loose(e) == 0 && t.cx.level(e) > 0 && t.cx.quiet(|c| c.infer(e)) == a { r.push(e) } todo.extend(t.cx.spine(e).1) }
            n => { n.map(|x, _| { todo.push(x); x }); }
        }
    }
    r.truncate(8);
    r
}
/// The equations among the facts rewrite the goal, and a solver proves what is left.
fn rewritten(t: &mut Tr, site: E, proof: E, p: E, facts: &[(E, E)]) -> Option<(A, Sh, E)> {
    if !t.cx.is(p, "Eq") { return None }
    let (mut q, mut used) = (p, vec![]);
    for _ in 0..2 { for &(x, f) in facts { if let Some(("Eq", ys)) = parts(t, f) { if !matches!(t.cx.n(ys[1]), Local(..)) && !matches!(t.cx.n(ys[0]), Sort(_)) {
        let r = replaced(t, q, ys[1], ys[2], &mut Map::default());
        if r != q && replaced(t, ys[2], ys[1], p, &mut Map::default()) == ys[2] { q = r; if !used.contains(&(x, f)) { used.push((x, f)) } }
    } } } }
    if used.is_empty() || used.len() > 8 || !sound(t, q) { return None }
    let key = t.site(site, "rewritten")?;
    let (x, s1, q1) = ring(t, proof, q).or_else(|| abel(t, proof, q)).or_else(|| products(t, proof, q))?;
    let path = t.sh(Shape::Path);
    let mut ys = vec![];
    for &(x, f) in &used { let y = t.check(x, f, path); ys.push(if t.l.o.inferable(y) { y } else { let u = t.form_ty(path, f); t.l.o.mk(AN::Ann(u, y)) }) }
    ys.push(t.coerce(x, s1, q1, path, q));
    let r = t.l.o.raw(&format!("csimp ({}) $", vec!["$,"; used.len()].join(", ")), &ys);
    log(t, "rewritten");
    Some((t.mark(key, r), path, p))
}
/// A tautology, once the sets of bounds that cannot hold together are facts: each by linarith.
fn by_bounds(t: &mut Tr, site: E, proof: E, facts: &[(E, E)], p: E) -> Option<(A, Sh, E)> {
    let mut atoms = vec![];
    let g = formula(t, &mut atoms, p);
    let mut fs: Vec<Fm> = facts.iter().map(|f| formula(t, &mut atoms, f.1)).collect();
    let a = atoms.iter().find_map(|&q| match parts(t, q) { Some(("LE.le" | "LT.lt", xs)) if !t.cx.is(xs[0], "Nat") => Some(xs[0]), _ => None })?;
    if atoms.len() > 16 || !may(t, 1) { return None }
    let k = known(t, a, &[&atoms[..], &[proof]].concat());
    let (order, _, field) = (k.order?, k.strict?, k.field.is_some());
    k.field.or(k.ring)?;
    let mut facts = facts.to_vec();
    for q in atoms.clone() { if let Some(("Eq", xs)) = parts(t, q) { if xs[0] == a { let x = t.cx.call("lt_trichotomy", &[k.u], &[a, order, xs[1], xs[2]]); let r = t.cx.quiet(|c| c.infer(x)); fs.push(formula(t, &mut atoms, r)); facts.push((x, r)) } } }
    fn model(g: &Fm, fs: &[Fm], v: &mut Vec<Option<bool>>) -> bool {
        let mut wait = match holds(g, v) { Ok(true) => return false, Ok(false) => None, Err(i) => Some(i) };
        for f in fs { match holds(f, v) { Ok(false) => return false, Err(i) => { wait.get_or_insert(i); } _ => {} } }
        let Some(i) = wait else { return true };
        [true, false].into_iter().any(|b| { v[i] = Some(b); model(g, fs, v) }) || { v[i] = None; false }
    }
    for _ in 0..10 {
        let mut v = vec![None; atoms.len()];
        if !model(&g, &fs, &mut v) { return tautology(t, site, &facts, p, false) }
        // the bounds that this case holds; a denial is turned round
        let mut held: Vec<(E, E, bool)> = vec![];
        for (&q, x) in atoms.iter().zip(&v) { if let (Some((f @ ("LE.le" | "LT.lt" | "Eq"), xs)), Some(x)) = (parts(t, q), *x) { if xs[0] == a && (x || f != "Eq") {
            let turned = if x { q } else { let no = con(t, "Not", &[q]); let h = t.cx.local(t.cx.above(&[q]), no, 0); let y = t.cx.call(if f == "LE.le" { "lt_of_not_ge" } else { "le_of_not_gt" }, &[k.u], &[a, order, xs[3], xs[2], h]); t.cx.quiet(|c| c.infer(y)) };
            held.push((q, turned, x))
        } } }
        let absurd = |t: &mut Tr, held: &[(E, E, bool)]| {
            let mut rd = reader(a, false, true, field);
            let l = held.iter().map(|h| rd.fact(t, h.1)).collect::<Option<Vec<E>>>()?.into_iter().reduce(|x, y| con(t, "Solver.Fact.and", &[x, y]))?;
            let (yes, no, r) = (con(t, "Bool.true", &[]), con(t, "Bool.false", &[]), con(t, "Solver.Fact.no", &[]));
            let flags = con(t, "Solver.Flags.mk", &[yes, if field { yes } else { no }, if field { yes } else { no }]);
            let test = con(t, "Solver.follows", &[flags, l, r]);
            t.l.dec.arith.spent += 20_000;
            (t.l.dec.arith.spent < FUEL && t.cx.quiet(|c| c.bounded(300_000, |c| c.whnf(test))) == Some(yes)).then_some(())
        };
        let n = held.len().min(10);
        let mut sets: Vec<u32> = (1..1u32 << n).filter(|s| s.count_ones() <= 3).collect();
        sets.sort_by_key(|s| s.count_ones());
        let some = |s: u32| held.iter().enumerate().filter(|x| s >> x.0 & 1 == 1).map(|x| *x.1).collect::<Vec<_>>();
        let found = sets.into_iter().find(|&s| absurd(t, &some(s)).is_some())?;
        let few = some(found);
        let (mut hs, mut cert) = (vec![], None);
        for &(q, _, x) in &few {
            let ty = if x { q } else { con(t, "Not", &[q]) };
            let h = t.fresh(u32::MAX, ty, DATA, &[&[p, site][..], &hs].concat());
            hs.push(h);
            let (f, xs) = parts(t, q)?;
            let y = if x { h } else { con2(t, "Iff.mp", |t| { let l = t.cx.call(if f == "LE.le" { "not_le" } else { "not_lt" }, &[k.u], &[a, order, xs[2], xs[3]]); let s = t.cx.quiet(|c| c.infer(l)); let zs = t.cx.spine(s).1; vec![zs[0], zs[1], l, h] }) };
            cert = Some(match cert { None => y, Some(c) => t.cx.call("Mathlib.Tactic.Linarith.add_neg", &[k.u], &[c, y]) })
        }
        // what linarith would leave: the rule reads its leaves alone
        let (z, c) = (t.cx.lzero(), cert?);
        let c = t.cx.call("Eq.mp", &[z], &[p, p, p, c]);
        let partial = t.cx.call("LinearOrder.toPartialOrder", &[k.u], &[a, order]);
        let pre = t.cx.call("PartialOrder.toPreorder", &[k.u], &[a, partial]);
        let any = parts(t, few[0].0)?.1.pop()?;
        let x = t.cx.call("Mathlib.Tactic.Linarith.lt_irrefl", &[k.u], &[a, pre, any, c]);
        let no = con(t, "False", &[]);
        let (x, q) = (t.cx.bind(Lam, &hs, x), t.cx.bind(Pi, &hs, no));
        fs.push(formula(t, &mut atoms, q));
        facts.push((x, q))
    }
    None
}
/// The two cases of each 'if' in the statements.
fn choices(t: &mut Tr, es: &[E], known: &[(E, E)]) -> Vec<E> {
    let (mut r, mut todo, mut seen) = (vec![], es.to_vec(), Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) || matches!(t.cx.n(e), Local(..)) { continue }
        if let (Some(("ite", xs)), 0) = (parts(t, e), t.cx.loose(e)) { if xs.len() == 5 && r.len() < 6 { let Const(_, ls) = t.cx.n(t.cx.head(e)) else { unreachable!() }; let (ls, no) = (t.cx.ls(ls), con(t, "Not", &[xs[1]]));
            r.push(if let Some(k) = known.iter().find(|k| k.1 == xs[1]) { t.cx.call("ite_eq_left", &ls, &[xs[1], xs[2], k.0, xs[0], xs[3], xs[4]]) }
                else if let Some(k) = known.iter().find(|k| k.1 == no) { t.cx.call("ite_eq_right", &ls, &[xs[1], xs[2], k.0, xs[0], xs[3], xs[4]]) } else { t.cx.call("ite_cases", &ls, &xs) })
        } }
        if let (Some(("dite", xs)), 0) = (parts(t, e), t.cx.loose(e)) { if xs.len() == 5 && r.len() < 6 {
            let Const(_, ls) = t.cx.n(t.cx.head(e)) else { unreachable!() };
            let (ls, no) = (t.cx.ls(ls), con(t, "Not", &[xs[1]]));
            let same = match parts(t, xs[1]) { Some(("Eq", ys)) if ys[1] == ys[2] => { let u = t.cx.sort_of(ys[0]); Some(t.cx.call("Eq.refl", &[u], &ys[..2])) } _ => None };
            let yes = same.or_else(|| known.iter().find(|k| alike(t, k.1, xs[1], 2000)).map(|k| k.0));
            if let Some(h) = yes { r.push(t.cx.call("dite_eq_left", &ls, &[xs[1], xs[2], h, xs[0], xs[3], xs[4]])) }
            else if let Some(k) = known.iter().find(|k| alike(t, k.1, no, 2000)) { r.push(t.cx.call("dite_eq_right", &ls, &[xs[1], xs[2], k.0, xs[0], xs[3], xs[4]])) }
        } }
        t.cx.n(e).map(|x, _| { todo.push(x); x });
    }
    r
}
/// What grind has proved: the goal's binders are entered, then a tautology over the lemmas' instances, else antt's grind.
fn ground(t: &mut Tr, site: E, proof: E, p: E, facts: Vec<(E, E)>, bound: Option<E>, numbers: bool, witnesses: Vec<E>) -> Option<(A, Sh, E)> {
    deep();
    t.l.dec.arith.steps += 1;
    if t.l.dec.arith.steps > 120 { return None }
    grounded(t, site, proof, p, facts, bound, numbers, witnesses)
}
fn grounded(t: &mut Tr, site: E, proof: E, p: E, mut facts: Vec<(E, E)>, bound: Option<E>, numbers: bool, mut witnesses: Vec<E>) -> Option<(A, Sh, E)> {
    let s = t.shape_of(p, Style::Native, false);
    if let (Pi(d, b), Shape::Pi(ds, _)) = (t.cx.n(p), t.shape(s)) {
        let x = t.fresh(p, d, ds.map_or(DATA, proof_tag), &[&[site, p][..], &witnesses].concat());
        let own = !witnesses.is_empty() && witnesses[0] == p;
        let proof = if own { proof } else { match (t.cx.n(proof), parts(t, proof)) {
            (Lam(_, r), _) => t.cx.inst(r, &[x]),
            (_, Some(("Lean.Grind.intro_with_eq", xs))) if xs.len() == 5 => { let z = t.cx.lzero(); let h = t.cx.call("Eq.mp", &[z], &[xs[0], xs[1], xs[3], x]); t.cx.beta(xs[4], &[h]) }
            _ => t.cx.app(proof, x),
        } };
        let b = t.cx.inst(b, &[x]);
        let b = t.cx.head_beta(b);
        if own { witnesses[0] = b }
        if ds.is_some() { let d = t.cx.head_beta(d); conjuncts(t, x, d, &mut facts) } else if own { witnesses.push(x) }
        let (r, s1, q) = ground(t, site, proof, b, facts, bound, numbers, witnesses)?;
        let Shape::Pi(_, c) = t.shape(s) else { unreachable!() };
        let (r, v) = (t.coerce(r, s1, q, c, b), t.v(x, false));
        return Some((t.l.o.lam(v, r), s, p))
    }
    let deeper = |w: &[E], q: E| { let mut w = if w.is_empty() { vec![q] } else { w.to_vec() }; w[0] = q; w };
    if t.cx.is(p, "Eq") {
        let xs = t.cx.spine(p).1;
        let by_iff = matches!(t.cx.n(xs[0]), Sort(_)) && xs[1..].iter().any(|&x| binds(t, proof, x, &witnesses));
        if let Some(g) = if by_iff { Some(con(t, "propext", &xs[1..])) } else { extensional(t, proof, p, &witnesses) } {
            let (f, sh, ty) = t.infer(g);
            if let (Shape::Pi(Some(d), c), Pi(dom, r)) = (t.shape(sh), t.cx.n(ty)) {
                let (x, s1, q) = ground(t, site, proof, dom, facts, bound, numbers, deeper(&witnesses, dom))?;
                let x = t.coerce(x, s1, q, d, dom);
                return Some((t.l.o.app(f, x), c, r))
            }
        }
    }
    if let Some(q) = unfolded(t, proof, p) { return ground(t, site, proof, q, facts, bound, numbers, deeper(&witnesses, q)) }
    let mut facts_injective: Vec<(E, E)> = facts.iter().filter(|f| t.cx.is(f.1, "Function.Injective")).map(|f| (f.0, t.cx.spine(f.1).1[2])).collect();
    let as_said = facts.clone();
    for f in &mut facts { if let Some(q) = unfolded(t, proof, f.1) { f.1 = q } }
    let ls = lemmas(t, proof, witnesses.get(1..).unwrap_or(&[]), &as_said);
    let (exts, rest): (Vec<_>, Vec<_>) = ls.into_iter().partition(|l| matches!(l, Ok(x) if parts(t, *x).is_some_and(|f| f.0.ends_with(".ext"))));
    let (exts, mut ls): (Vec<E>, _) = (exts.into_iter().flatten().collect(), rest);
    ls.retain(|l| witnesses.is_empty() || !matches!(l, Err(h) if t.cx.head_const(*h).is_some_and(|c| show(c).ends_with("ext"))));
    ls.retain(|&l| { let x = l.unwrap_or_else(|h| h); let q = t.cx.quiet(|c| c.infer(x)); !(t.cx.head_const(x).is_some_and(|c| show(c).ends_with(".eq_1")) && matches!(parts(t, q), Some(("Eq", ys)) if matches!(t.cx.n(ys[0]), Sort(_)) && matches!(t.cx.n(ys[2]), Pi(..)))) });
    if ls.len() > 40 { log(t, "grind-many"); return None }
    let meaning = |t: &mut Tr, l: E| { let q = t.cx.quiet(|c| c.infer(l)); let q = t.cx.head_beta(q); match parts(t, q) { Some(("Iff", xs)) if xs.len() == 2 => Some((xs[0], xs[1], l)),
        Some(("Eq", xs)) if matches!(t.cx.n(xs[0]), Sort(_)) => Some((xs[1], xs[2], con(t, "Iff.of_eq", &[xs[1], xs[2], l]))), _ => None } };
    fn near(t: &mut Tr, proof: E, b: E) -> bool { matches!(t.cx.n(b), Pi(_, r) if t.cx.loose(r) > 0) || t.cx.is(b, "Exists") || unfolded(t, proof, b).is_some() || t.cx.is(b, "And") && t.cx.spine(b).1.iter().any(|&x| near(t, proof, x)) }
    let quantifies = |t: &mut Tr, b: E| near(t, proof, b);
    let means: Vec<(E, E, E)> = ls.iter().flatten().filter_map(|&l| meaning(t, l)).collect();
    let deep = witnesses.len() <= 8 && (means.iter().any(|m| quantifies(t, m.1)) || t.cx.spine(p).1.iter().any(|&x| quantifies(t, x)));
    if let Some((f @ ("Iff" | "And"), xs)) = parts(t, p) {
        if xs.len() == 2 && (deep || xs.iter().any(|&x| binds(t, proof, x, &witnesses))) {
            let qs = if f == "And" { [xs[0], xs[1]] } else { [t.cx.mk(Pi(xs[0], xs[1])), t.cx.mk(Pi(xs[1], xs[0]))] };
            let mut r = vec![];
            for q in qs {
                let (x, s1, q1) = ground(t, site, proof, q, facts.clone(), bound, numbers, deeper(&witnesses, q))?;
                let s2 = t.shape_of(q, Style::Native, false);
                r.push(t.coerce(x, s1, q1, s2, q))
            }
            return Some((t.l.o.tuple(&r), s, p))
        }
    }
    if let (Some(("Not", xs)), true) = (parts(t, p), deep) { let no = con(t, "False", &[]); let q = t.cx.mk(Pi(xs[0], no)); return ground(t, site, proof, q, facts, bound, numbers, deeper(&witnesses, q)) }
    // a lemma that says what the goal or a fact means is applied, where a quantifier is near
    let useful: Vec<(E, E, E)> = if deep { means.iter().copied().filter(|&(a, b, _)| quantifies(t, b) || t.cx.is(b, "And") || means.iter().any(|m| m.0 == b && m.1 != a && quantifies(t, m.1))).collect() } else { vec![] };
    let leads = |t: &mut Tr, x: E| t.cx.is(x, "Exists") || means.iter().any(|m| m.0 == x && t.cx.is(m.1, "Exists"));
    for &(a, b, iff) in &means { if deep && t.cx.is(b, "Or") && t.cx.spine(b).1.iter().any(|&x| leads(t, x)) { if let Some(i) = (0..facts.len()).find(|&i| alike(t, facts[i].1, a, 3000)) {
        facts[i] = (con(t, "Iff.mp", &[a, b, iff, facts[i].0]), b);
        return ground(t, site, proof, p, facts, bound, numbers, deeper(&witnesses, p))
    } } }
    if let Some(i) = (0..facts.len()).find(|&i| deep && t.cx.is(facts[i].1, "Or") && t.cx.spine(facts[i].1).1.iter().any(|&x| leads(t, x))) {
        let (x, q) = facts.remove(i);
        let xs = t.cx.spine(q).1;
        let g = con(t, "Or.elim", &[xs[0], xs[1], p, x]);
        let (mut f, mut sh, _) = t.infer(g);
        for a in xs {
            let (Shape::Pi(Some(d), c), dom) = (t.shape(sh), t.cx.mk(Pi(a, p))) else { return None };
            let (y, s1, q) = ground(t, site, proof, dom, facts.clone(), bound, numbers, deeper(&witnesses, dom))?;
            let y = t.coerce(y, s1, q, d, dom);
            (f, sh) = (t.l.o.app(f, y), c)
        }
        return Some((f, sh, p))
    }
    for &(a, b, iff) in &useful {
        if let Some(i) = (0..facts.len()).find(|&i| alike(t, facts[i].1, a, 3000)) {
            let x = facts.remove(i).0;
            let x = con(t, "Iff.mp", &[a, b, iff, x]);
            conjuncts(t, x, b, &mut facts);
            return ground(t, site, proof, p, facts, bound, numbers, deeper(&witnesses, p))
        }
    }
    for f in facts.clone() { if let (Some(("Not", xs)), true) = (parts(t, f.1), witnesses.len() <= 8 && !t.l.dec.arith.denied.contains(&f.1)) { if let Pi(d, b) = t.cx.n(xs[0]) { if t.cx.loose(b) > 0 && !t.cx.is_prop(d) {
        let (u, m) = (t.cx.sort_of(d), t.cx.remk(xs[0], Lam(d, b)));
        let l = t.cx.call("Classical.not_forall", &[u], &[d, m]);
        let q = t.cx.quiet(|c| c.infer(l));
        let ys = t.cx.spine(q).1;
        facts.push((con(t, "Iff.mp", &[ys[0], ys[1], l, f.0]), ys[1]));
        t.l.dec.arith.denied.push(f.1)
    } } } }
    if let Some(i) = (0..facts.len()).find(|&i| t.cx.is(facts[i].1, "Exists") && witnesses.len() <= 8) {
        let (x, q) = facts.remove(i);
        let (h, xs) = t.cx.spine(q);
        let Const(_, us) = t.cx.n(h) else { unreachable!() };
        let us = t.cx.ls(us);
        let g = t.cx.call("Exists.elim", &us, &[xs[0], xs[1], p, x]);
        let (f, sh, ty) = t.infer(g);
        let (Shape::Pi(Some(d), c), Pi(dom, _)) = (t.shape(sh), t.cx.n(ty)) else { return None };
        let (y, s1, q) = ground(t, site, proof, dom, facts, bound, numbers, deeper(&witnesses, dom))?;
        let y = t.coerce(y, s1, q, d, dom);
        return Some((t.l.o.app(f, y), c, p))
    }
    for &(a, b, iff) in &useful {
        if alike(t, p, a, 3000) {
            let g = con(t, "Iff.mpr", &[a, b, iff]);
            let (f, sh, _) = t.infer(g);
            let Shape::Pi(Some(d), c) = t.shape(sh) else { return None };
            let (x, s1, q) = ground(t, site, proof, b, facts, bound, numbers, deeper(&witnesses, b))?;
            let x = t.coerce(x, s1, q, d, b);
            return Some((t.l.o.app(f, x), c, a))
        }
    }
    ls.extend(operations(t, proof).into_iter().map(Ok));
    let mut all = facts.clone();
    for &x in ls.iter().flatten() { if bound.is_none_or(|b| !names_local(t, &Leaf::One(x), b)) { let q = t.cx.quiet(|c| c.infer(x)); let q = t.cx.head_beta(q); if t.cx.is(q, "Function.Injective") { facts_injective.push((x, t.cx.spine(q).1[2])) } let q = unfolded(t, proof, q).unwrap_or(q); all.push((x, q)) } }
    for &w in witnesses.iter().skip(1) { let ty = t.cx.local_type(w); if let (Some(("Subtype", xs)), Const(_, us)) = (parts(t, ty), t.cx.n(t.cx.head(ty))) {
        let us = t.cx.ls(us);
        let (x, v) = (t.cx.call("Subtype.property", &us, &[xs[0], xs[1], w]), t.cx.call("Subtype.val", &us, &[xs[0], xs[1], w]));
        let q = t.cx.beta(xs[1], &[v]);
        if !all.iter().any(|f| f.1 == q) { all.push((x, q)) }
    } }
    let said: Vec<E> = all.iter().map(|f| f.1).chain([p]).collect();
    let numbers = numbers || may(t, 3) && counts(t, &said);
    for (x, f) in facts_injective { for y in injections(t, x, f, &said) { let q = t.cx.quiet(|c| c.infer(y)); let q = t.cx.quiet(|c| c.whnf_core(q)); all.push((y, q)) } }
    for x in choices(t, &said, &all.clone()) { let q = t.cx.quiet(|c| c.infer(x)); let q = match parts(t, q) { Some(("Eq", ys)) => { let (h, b) = (t.cx.head(q), t.cx.head_beta(ys[2])); t.cx.apps(h, &[ys[0], ys[1], b]) } _ => q }; all.push((x, q)) }
    if let Some(r) = tautology(t, site, &all, p, true) { return Some(r) }
    if t.cx.is(p, "Exists") {
        let within: Vec<E> = all.iter().flat_map(|f| [f.0, f.1]).chain(witnesses.iter().skip(1).copied()).collect();
        if let Some(r) = witnessed(t, site, &all, &within, p, &mut 60, &[]) { return Some(r) }
        let bare: Vec<E> = ls.iter().filter_map(|l| l.err()).collect();
        if let Some(r) = witnessed(t, site, &all, &within, p, &mut 30, &bare) { return Some(r) }
        if let Some(key) = t.site(site, "grind").filter(|_| t.l.dec.arith.strict == 0) { let r = tactic_call(t, "grind", p, &facts, &ls, bound, numbers); log(t, "grind"); return Some((t.mark(key, r), s, p)) }
    }
    // over a field or a ring, the solvers
    let mut flat = vec![];
    for &(x, q) in &all { conjuncts(t, x, q, &mut flat) }
    let cmp: Vec<(E, E)> = flat.iter().filter_map(|&(x, q)| comparison(t, q).map(|a| (x, a))).collect();
    let a = comparison(t, p).or(if t.cx.is(p, "False") { cmp.first().map(|c| c.1) } else { None });
    if let Some(a) = a.filter(|&a| !t.cx.is(a, "Nat") && !matches!(t.cx.n(a), Sort(_))) {
        let ls: Vec<Leaf> = cmp.iter().filter(|c| c.1 == a).map(|c| Leaf::One(c.0)).collect();
        if may(t, 1) && ls.len() <= 12 { if let Some(r) = linear(t, site, a, &ls, p, &[p, proof]) { return Some(r) } }
        if may(t, 2) && t.cx.is(p, "Eq") {
            let k = known(t, a, &[p, proof]);
            let mut rd = reader(a, false, true, true);
            let fs: Vec<E> = flat.iter().filter(|f| rd.claim(t, f.1).is_some()).map(|f| f.0).collect();
            if fs.len() <= 12 { if let Some(r) = settle(t, site, a, &k, &fs, p) { return Some(r) } }
        }
    }
    if let Some(r) = inside(t, proof, p, &flat) { return Some(r) }
    if let Some(r) = rewritten(t, site, proof, p, &flat) { return Some(r) }
    if let Some(r) = by_bounds(t, site, proof, &all, p) { return Some(r) }
    if numbers { if let Some(r) = counted(t, site, &all, p, bound, 99) { return Some(r) } }
    if numbers && t.l.dec.arith.strict == 0 && ls.iter().all(|l| l.is_ok()) {
        let numeric = readable(t, p);
        let used: Vec<(E, E)> = all.iter().copied().filter(|f| !matches!(t.cx.n(f.1), Pi(..)) && readable(t, f.1)).collect();
        if numeric && used.len() == all.len() && !forks(t, s) && used.iter().all(|f| { let s = t.shape_of(f.1, Style::Native, false); !branches(t, s) || matches!(t.shape(s), Shape::Or(a, b) if !branches(t, a) && !branches(t, b)) }) {
            if let Some(key) = t.site(site, "omega") {
                let mut r = tactic_call(t, "omega", p, &used, &[], bound, true);
                if !numeric { let l = t.form_lev(s, p); r = t.l.o.call("absurd", &l, &[r]) }
                log(t, "grind-omega");
                return Some((t.mark(key, r), s, p))
            }
        }
    }
    if numbers && t.l.dec.arith.strict == 0 && ls.iter().all(|l| l.is_ok()) {
        let mut atoms = vec![];
        for q in all.iter().map(|f| f.1).chain([p]) { formula(t, &mut atoms, q); }
        let foreign = |t: &mut Tr, a: E| matches!(t.cx.n(a), Pi(..)) || t.cx.is(a, "Exists") || t.cx.is(a, "Eq") && !readable(t, a);
        if !atoms.iter().any(|&a| foreign(t, a)) { if let Some(r) = by_cases(t, site, "omega", p, &all, &[], bound, true) { return Some(r) } }
    }
    if let Some(fs) = congruent(t, &all, p) { if let Some(r) = by_cases(t, site, "few", p, &fs, &[], bound, false) { return Some(r) } }
    let bare: Vec<E> = ls.iter().filter_map(|l| l.err()).collect();
    let mut full = all.clone();
    for x in exts { let q = t.cx.quiet(|c| c.infer(x)); full.push((x, q)) }
    for round in 0..3 {
        if !saturate(t, &mut full, &bare, p, witnesses.get(1..).unwrap_or(&[])) && (round > 0 || full.len() == all.len()) { break }
        // a long list of instances is left to grind
        t.l.dec.arith.most = t.site(site, "grind-cases").map(|_| 7);
        let r = tautology(t, site, &full, p, true);
        let most = t.l.dec.arith.most.take();
        if r.is_some() { return r }
        if numbers { if let Some(r) = counted(t, site, &full, p, bound, most.unwrap_or(99)) { return Some(r) } }
        if let Some(fs) = congruent(t, &full, p).filter(|fs| fs.len() <= most.unwrap_or(99)) { if let Some(r) = by_cases(t, site, "few", p, &fs, &[], bound, false) { return Some(r) } }
    }
    let last = t.l.dec.arith.strict > 0 || t.site(site, "grind-cases").is_none() && t.site(site, "grind").is_none();
    if last && witnesses.len() <= 8 {
        let mut atoms = vec![];
        for q in full.iter().map(|f| f.1).collect::<Vec<_>>() { formula(t, &mut atoms, q); }
        // what exists by the facts is named
        for a in atoms.iter().copied().filter(|&a| a != p).collect::<Vec<_>>() { if let (Some(("Exists", xs)), false) = (parts(t, a), t.l.dec.arith.named.contains(&a)) {
            let Some((x, s1, q1)) = tautology(t, a, &full, a, false) else { continue };
            let Const(_, us) = t.cx.n(t.cx.head(a)) else { continue };
            let us = t.cx.ls(us);
            let g = t.cx.call("Exists.elim", &us, &[xs[0], xs[1], p]);
            let (f, sh, ty) = t.infer(g);
            let (Shape::Pi(Some(d), sh), Pi(_, ty)) = (t.shape(sh), t.cx.n(ty)) else { continue };
            let (Shape::Pi(Some(d2), c), Pi(dom, _)) = (t.shape(sh), t.cx.n(ty)) else { continue };
            t.l.dec.arith.named.push(a);
            let r = ground(t, dom, proof, dom, facts.clone(), bound, numbers, deeper(&witnesses, dom));
            t.l.dec.arith.named.pop();
            let Some((y, s2, q2)) = r else { continue };
            let r = [t.coerce(x, s1, q1, d, a), t.coerce(y, s2, q2, d2, dom)];
            return Some((t.l.o.apps(f, &r), c, p))
        } }
    }
    // cases on a statement for all x: it is a fact, or has a counterexample. Only what can be foreseen may close them.
    if t.l.dec.arith.strict < 2 && (t.l.dec.arith.strict > 0 || t.site(site, "grind-cases").is_none()) {
        let mut atoms = vec![];
        for q in full.iter().map(|f| f.1).chain([p]).collect::<Vec<_>>() { if !matches!(t.cx.n(q), Pi(_, b) if t.cx.loose(b) > 0) { formula(t, &mut atoms, q); } }
        atoms.retain(|&a| matches!(t.cx.n(a), Pi(d, _) if !t.cx.is_prop(d)) && { let no = con(t, "Not", &[a]); !facts.iter().any(|f| f.1 == a || f.1 == no) });
        let (mut todo, mut seen) = (said.clone(), Set::default());
        while let Some(e) = todo.pop() {
            if !seen.insert(e) || matches!(t.cx.n(e), Local(..)) { continue }
            if let (Some(("dite" | "ite", xs)), 0) = (parts(t, e), t.cx.loose(e)) { if xs.len() == 5 { let no = con(t, "Not", &[xs[1]]); if !facts.iter().any(|f| f.1 == xs[1] || f.1 == no) && !atoms.contains(&xs[1]) { atoms.insert(0, xs[1]) } } }
            t.cx.n(e).map(|x, _| { todo.push(x); x });
        }
        for u in atoms.into_iter().take(3) {
            t.l.dec.arith.strict += 1;
            let r = (|| {
                let (no, em) = (con(t, "Not", &[u]), con(t, "Classical.em", &[u]));
                t.l.dec.arith.denied.retain(|&x| x != no);
                let g = con(t, "Or.elim", &[u, no, p, em]);
                let (mut f, mut sh, _) = t.infer(g);
                for a in [u, no] {
                    let (Shape::Pi(Some(d), c), dom) = (t.shape(sh), t.cx.mk(Pi(a, p))) else { return None };
                    let (y, s1, q) = ground(t, dom, proof, dom, facts.clone(), bound, numbers, deeper(&witnesses, dom))?;
                    let y = t.coerce(y, s1, q, d, dom);
                    (f, sh) = (t.l.o.app(f, y), c)
                }
                Some((f, sh, p))
            })();
            t.l.dec.arith.strict -= 1;
            if r.is_some() { return r }
        }
    }
    if t.l.dec.arith.strict > 0 { return None }
    all.retain(|&(l, _)| { let q = t.cx.quiet(|c| c.infer(l)); let q = t.cx.head_beta(q);
        let xs = match parts(t, q) { Some(("Iff", xs)) => xs, Some(("Eq", xs)) if matches!(t.cx.n(xs[0]), Sort(_)) => xs[1..].to_vec(), _ => return true };
        !facts.iter().any(|f| f.1 == xs[1]) || !matches!(t.cx.n(xs[1]), Pi(..)) });
    if let Some(r) = by_cases(t, site, "grind", p, &all, &ls.iter().copied().filter(|l| l.is_err()).collect::<Vec<_>>(), bound, numbers) { return Some(r) }
    let key = t.site(site, "grind")?;
    let r = tactic_call(t, "grind", p, &facts, &ls, bound, numbers);
    log(t, "grind");
    Some((t.mark(key, r), s, p))
}
/// The statement of leibniz with its motive applied.
fn tidy(t: &mut Tr, q: E) -> E {
    let Pi(a, b) = t.cx.n(q) else { return q };
    let Some(("Iff", xs)) = parts(t, b) else { return q };
    let (x, y) = (t.cx.head_beta(xs[0]), t.cx.head_beta(xs[1]));
    let b = con(t, "Iff", &[x, y]);
    t.cx.mk(Pi(a, b))
}
fn conjuncts(t: &mut Tr, x: E, q: E, out: &mut Vec<(E, E)>) {
    deep();
    match parts(t, q) {
        Some(("And", ys)) if ys.len() == 2 => for (k, f) in ["And.left", "And.right"].into_iter().enumerate() { let y = con(t, f, &[ys[0], ys[1], x]); conjuncts(t, y, ys[k], out) },
        _ => out.push((x, q)),
    }
}
enum Fm { Atom(usize), Yes, No, Two(u8, Box<Fm>, Box<Fm>) }
fn formula(t: &mut Tr, atoms: &mut Vec<E>, p: E) -> Fm {
    deep();
    let p = t.cx.head_beta(p);
    let p = t.view(p);
    let two = |t: &mut Tr, atoms: &mut Vec<E>, k, a, b| { let a = formula(t, atoms, a); Fm::Two(k, Box::new(a), Box::new(formula(t, atoms, b))) };
    if let Pi(a, b) = t.cx.n(p) { if t.cx.loose(b) == 0 && t.cx.is_prop(a) { return two(t, atoms, 2, a, b) } }
    match parts(t, p) {
        Some(("And", xs)) if xs.len() == 2 => two(t, atoms, 0, xs[0], xs[1]), Some(("Or", xs)) if xs.len() == 2 => two(t, atoms, 1, xs[0], xs[1]),
        Some(("Iff", xs)) if xs.len() == 2 => two(t, atoms, 3, xs[0], xs[1]),
        Some(("Eq", xs)) if xs.len() == 3 && matches!(t.cx.n(xs[0]), Sort(l) if t.cx.is_zero(l)) => two(t, atoms, 4, xs[1], xs[2]),
        Some(("Not", xs)) if xs.len() == 1 => Fm::Two(2, Box::new(formula(t, atoms, xs[0])), Box::new(Fm::No)),
        Some(("True", _)) => Fm::Yes, Some(("False", _)) => Fm::No,
        _ if t.l.dec.arith.written => Fm::Atom(atoms.iter().position(|&a| a == p).unwrap_or_else(|| { atoms.push(p); atoms.len() - 1 })),
        _ => { let i = place(t, atoms, p); let Nat(i) = t.cx.n(i) else { unreachable!() }; Fm::Atom(t.cx.nats[i as usize].small().unwrap() as usize) }
    }
}
/// The value under a partial assignment, or an atom on which it waits.
fn holds(f: &Fm, v: &[Option<bool>]) -> Result<bool, usize> {
    match f { Fm::Atom(i) => v[*i].ok_or(*i), Fm::Yes => Ok(true), Fm::No => Ok(false),
        Fm::Two(k, a, b) => { let (a, b) = (holds(a, v), holds(b, v)); match (k, a, b) {
            (0, Ok(false), _) | (0, _, Ok(false)) => Ok(false), (1, Ok(true), _) | (1, _, Ok(true)) | (2, Ok(false), _) | (2, _, Ok(true)) => Ok(true),
            (_, Err(i), _) | (_, _, Err(i)) => Err(i), (0, ..) => Ok(true), (1 | 2, ..) => Ok(false), (_, Ok(a), Ok(b)) => Ok(a == b) } } }
}
/// used: the facts that closed a case.
fn entailed(g: &Fm, fs: &[(usize, &Fm)], v: &mut Vec<Option<bool>>, left: &mut u32, used: &mut Vec<bool>) -> bool {
    let mut wait = match holds(g, v) { Ok(true) => return true, Ok(false) => None, Err(i) => Some(i) };
    let mut open = vec![];
    for &(k, f) in fs { match holds(f, v) { Ok(false) => { used[k] = true; return true } Err(i) => open.push((k, f, i)), _ => {} } }
    // an atom of which one value closes the case at once
    let forced = open.iter().find(|x| [true, false].into_iter().any(|b| { v[x.2] = Some(b); let r = holds(x.1, v) == Ok(false); v[x.2] = None; r }));
    wait = forced.map(|x| x.2).or(wait).or(open.first().map(|x| x.2));
    let Some(i) = wait.filter(|_| *left > 0) else { return false };
    *left -= 1;
    let rest: Vec<(usize, &Fm)> = open.iter().map(|x| (x.0, x.1)).collect();
    let r = [true, false].into_iter().all(|b| { v[i] = Some(b); entailed(g, &rest, v, left, used) });
    v[i] = None;
    r
}
/// What the laws of an order say of the terms that the atoms compare.
fn by_orders(t: &mut Tr, atoms: &[E], within: E) -> Vec<E> {
    let here = decl(level::item_const(t.l.item).0).module;
    let Some(a) = atoms.iter().find_map(|&q| match parts(t, q) { Some(("LE.le" | "LT.lt", xs)) if xs.len() == 4 && !["Nat", "Int", "Fin"].iter().any(|n| t.cx.is(xs[0], n)) => Some(xs[0]), _ => None }) else { return vec![] };
    if find("le_total").is_none_or(|c| decl(c).module >= here) { return vec![] }
    let k = known(t, a, &[atoms, &[within]].concat());
    let partial = k.order.map(|o| t.cx.call("LinearOrder.toPartialOrder", &[k.u], &[a, o])).or(k.partial);
    let Some(pre) = partial.map(|o| t.cx.call("PartialOrder.toPreorder", &[k.u], &[a, o])).or(k.pre) else { return vec![] };
    let (mut terms, mut r) = (vec![], vec![]);
    let law = |t: &mut Tr, r: &mut Vec<E>, n: &str, xs: &[E]| if find(n).is_some_and(|c| decl(c).module < here) { r.push(t.cx.call(n, &[k.u], xs)) };
    let (mut atoms, mut at) = (atoms.to_vec(), 0);
    while at < atoms.len().min(60) { let q = atoms[at]; at += 1; if let Some((f @ ("LE.le" | "LT.lt" | "Eq"), xs)) = parts(t, q) { if xs[0] == a {
        let (x, y) = (xs[xs.len() - 2], xs[xs.len() - 1]);
        let mut bounds = false;
        if let (Some(o), true) = (k.order, f != "Eq") { for (z, w, left) in [(x, y, true), (y, x, false)] { if let Some((m @ ("Max.max" | "Min.min"), zs)) = parts(t, z) {
            let (m, rel) = (&m[4..], if f == "LE.le" { "le" } else { "lt" });
            let name = if left { format!("{m}_{rel}_iff") } else { format!("{rel}_{m}_iff") };
            if bounds || find(&name).is_none_or(|c| decl(c).module >= here) { continue }
            for ys in [[zs[2], zs[3], w], [w, zs[2], zs[3]]] {
                let l = t.cx.call(&name, &[k.u], &[a, o, ys[0], ys[1], ys[2]]);
                let s = t.cx.quiet(|c| c.infer(l));
                let lhs = t.cx.spine(s).1[0];
                if !bounds && alike(t, lhs, q, 3000) { bounds = true; r.push(l); formula(t, &mut atoms, s); }
            }
        } } }
        if let (None, false, "LE.le") = (k.order, bounds, f) { for (z, w, m, name, i) in [(x, y, "Max.max", "sup_le_iff", k.sup), (y, x, "Min.min", "le_inf_iff", k.inf)] { if let (Some(i), true) = (i, t.cx.is(z, m) && find(name).is_some_and(|c| decl(c).module < here)) {
            let zs = t.cx.spine(z).1;
            for ys in [[zs[2], zs[3], w], [w, zs[2], zs[3]]] {
                let l = t.cx.call(name, &[k.u], &[a, i, ys[0], ys[1], ys[2]]);
                let s = t.cx.quiet(|c| c.infer(l));
                let lhs = t.cx.spine(s).1[0];
                if !r.contains(&l) && alike(t, lhs, q, 3000) { r.push(l); formula(t, &mut atoms, s); }
            }
        } } }
        if k.order.is_none() { for z in [x, y] { for (m, names, i) in [("Max.max", ["le_sup_left", "le_sup_right"], k.sup), ("Min.min", ["inf_le_left", "inf_le_right"], k.inf)] { if let (Some(i), true) = (i, t.cx.is(z, m)) {
            let zs = t.cx.spine(z).1;
            for n in names { if find(n).is_some_and(|c| decl(c).module < here) { let l = t.cx.call(n, &[k.u], &[a, i, zs[2], zs[3]]); if !r.contains(&l) { r.push(l); let s = t.cx.quiet(|c| c.infer(l)); formula(t, &mut atoms, s); } } }
        } } } }
        if bounds || [x, y].iter().any(|&z| t.cx.is(z, "ite")) { continue }
        for z in [x, y] { if !terms.contains(&z) { terms.push(z) } }
        if f == "LT.lt" { law(t, &mut r, "lt_iff_le_not_ge", &[a, pre, x, y]) }
        if f == "Eq" {
            law(t, &mut r, "le_of_eq", &[a, pre, x, y]); law(t, &mut r, "ge_of_eq", &[a, pre, x, y]);
            if let Some(o) = partial { law(t, &mut r, "le_antisymm", &[a, o, x, y]) }
        }
    } } }
    if terms.len() > 7 { return vec![] }
    for &x in &terms { law(t, &mut r, "le_refl", &[a, pre, x]); for &y in &terms { if x != y {
        if let (Some(o), true) = (k.order, x < y) { law(t, &mut r, "le_total", &[a, o, x, y]) }
        for &z in &terms { if z != x && z != y { law(t, &mut r, "le_trans", &[a, pre, x, y, z]) } }
    } } }
    r
}
fn written(t: &mut Tr, f: &Fm) -> E {
    match f { Fm::Atom(i) => { let i = lit(t, *i as u32); con(t, "Solver.Fm.atom", &[i]) } Fm::Yes => con(t, "Solver.Fm.yes", &[]), Fm::No => con(t, "Solver.Fm.no", &[]),
        Fm::Two(k, a, b) => { let (a, b) = (written(t, a), written(t, b)); con(t, ["Solver.Fm.and", "Solver.Fm.or", "Solver.Fm.imp", "Solver.Fm.iff", "Solver.Fm.same"][*k as usize], &[a, b]) } }
}
/// p follows from the facts by the connectives alone.
fn tautology(t: &mut Tr, site: E, facts: &[(E, E)], p: E, more: bool) -> Option<(A, Sh, E)> {
    if !may(t, 5) || facts.len() > 330 || t.l.dec.arith.spent > FUEL { return None }
    t.l.dec.arith.spent += 3000 * facts.len() as u64;
    let mut atoms = vec![];
    let g = formula(t, &mut atoms, p);
    let fs: Vec<Fm> = facts.iter().map(|f| formula(t, &mut atoms, f.1)).collect();
    if atoms.len() > 80 { return None }
    let core = |on: &[bool]| { let mut used = vec![false; on.len()]; entailed(&g, &fs.iter().enumerate().filter(|x| on[x.0]).collect::<Vec<_>>(), &mut vec![None; atoms.len()], &mut (300_000 / (on.len() as u32 + 50)), &mut used).then_some(used) };
    let valid = |on: &[bool]| core(on).is_some();
    let mut on = vec![true; fs.len()];
    if let Some(used) = core(&on) { on = used } else {
        if !more || atoms.len() > 40 { return None }
        let (mut all, laws) = (facts.to_vec(), by_orders(t, &atoms, site));
        let eqs = if t.l.dec.arith.written { vec![] } else { by_equations(t, &atoms) };
        if !laws.is_empty() { if let Some(r) = ordered(t, site, facts, &eqs, &laws, p) { return Some(r) } }
        if t.l.dec.arith.written { return None }
        for x in [eqs, laws].concat() { if all.iter().any(|f| f.0 == x) { continue } let q = t.cx.quiet(|c| c.infer(x)); let q = tidy(t, q); all.push((x, q)) }
        return if all.len() > facts.len() { tautology(t, site, &all, p, false) } else { None }
    }
    for i in (0..on.len()).rev() { if on[i] { on[i] = false; on[i] = !valid(&on) } }
    if on.iter().filter(|&&x| x).count() > t.l.dec.arith.most.unwrap_or(99) { return None }
    let key = t.site(site, "tauto")?;
    let all = facts.iter().zip(&on).filter(|x| *x.1).map(|x| *x.0).rev().reduce(|(y, q), (x, p)| (con(t, "TrBase.both", &[p, q, x, y]), con(t, "And", &[p, q])));
    let h = all.map_or_else(|| con(t, "True", &[]), |x| x.1);
    let z = t.cx.lzero();
    let mut rd = reader(t.cx.mk(Sort(z)), true, false, false);
    let (l, r) = (formula(t, &mut rd.atoms, h), formula(t, &mut rd.atoms, p));
    let (l, r) = (written(t, &l), written(t, &r));
    let head = match all { Some((x, _)) => con(t, "tauto", &[h, p, x]), None => con(t, "by_tauto", &[p]) };
    let (x, s, q) = call(t, head, &rd, z, (l, r), (h, p), false)?;
    log(t, "tauto");
    Some((t.mark(key, x), s, q))
}
/// A long proof of what follows from the hypotheses by the connectives.
fn plain(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    let w = weight(t, e);
    if !(6..400).contains(&w) || t.l.dec.arith.failed.contains(&(e, e)) { return None }
    let q = t.view(p);
    if !matches!(t.cx.n(q), Pi(..)) && !parts(t, q).is_some_and(|f| ["And", "Or", "Iff", "Not", "False"].contains(&f.0) || f.0 == "LE.le" || f.0 == "LT.lt" || f.0 == "Eq" && mentions(t, &[e], |s| s.starts_with("Mathlib.Tactic.Order.")) || f.0 == "Eq" && matches!(t.cx.n(f.1[0]), Sort(_))) && !matches!(t.cx.n(t.cx.head(q)), Local(..)) { return None }
    let (mut facts, mut todo, mut seen) = (vec![], vec![e], Set::default());
    while let Some(x) = todo.pop() {
        if t.cx.level(x) == 0 || !seen.insert(x) { continue }
        match t.cx.n(x) { Local(_, ty, tag) => if tag > 1 && t.cx.is_prop(ty) { facts.push((x, ty)) }, n => { n.map(|y, _| { todo.push(y); y }); } }
    }
    facts.sort();
    t.l.dec.arith.written = true;
    let r = if facts.len() > 8 { None } else { tautology(t, e, &facts, p, true) };
    t.l.dec.arith.written = false;
    if r.is_none() { t.l.dec.arith.failed.insert((e, e)); }
    r
}

/// a = b in a commutative group or a module.
fn abel(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    let ("Eq", xs) = parts(t, p)? else { return None };
    if xs.len() != 3 || !may(t, 4) || weight(t, e) < if fam(t, e) & ABEL != 0 { 2 } else { 5 } || t.l.dec.arith.failed.contains(&(xs[1], p)) { return None }
    if !xs[1..].iter().any(|&x| parts(t, x).is_some_and(|f| ["HAdd.hAdd", "HSub.hSub", "Neg.neg", "HSMul.hSMul"].contains(&f.0))) { return None }
    let o = opened(t, e);
    let (v, k) = (xs[0], known(t, xs[0], &[p, o]));
    let (group, inst, z) = (k.group.is_some(), k.group.or(k.monoid)?, t.cx.lzero());
    let numbers = con(t, if group { "Int" } else { "Nat" }, &[]);
    let mut ways: Vec<Option<(E, E)>> = vec![None];
    ways.extend(k.modules.iter().map(|&m| Some(m)));
    for way in ways { for weak in [true, false] {
        let (head, mut rd, u) = match way {
            None => (t.cx.call(if group { "by_abel" } else { "by_abel_monoid" }, &[k.u], &[v, inst, xs[1], xs[2]]), reader(numbers, weak, group, false), z),
            Some((r, m)) => {
                let s = known(t, r, &[p, o]);
                let (name, ys, ring, field) = match (group, s.field, s.char0, s.ring, s.semiring, k.monoid) {
                    (true, Some(f), Some(c), ..) => ("by_vectors", vec![f, c, inst], true, true), (true, _, _, Some(a), ..) => ("by_module", vec![a, inst], true, false),
                    (_, _, _, _, Some(a), Some(b)) => ("by_semimodule", vec![a, b], false, false), _ => continue };
                (t.cx.call(name, &[s.u, k.u], &[&[r, v], &ys[..], &[m, xs[1], xs[2]]].concat()), reader(r, weak, ring, field), s.u)
            }
        };
        rd.vecs = Some((v, k.u, vec![]));
        let group = group && (way.is_none() || rd.ring);
        let whole = way.is_none() && !group;
        let (l, r) = (rd.vec(t, xs[1], group, whole), rd.vec(t, xs[2], group, whole));
        let Some(key) = t.site(p, if weak { "abel" } else { "abel-sealed" }) else { continue };
        if let Some((x, s, q)) = call(t, head, &rd, u, (l, r), (xs[1], xs[2]), false) { log(t, if weak { "abel" } else { "abel-sealed" }); return Some((t.mark(key, x), s, q)) }
    } }
    if parts(t, o).is_some_and(|f| f.0.starts_with("Mathlib.Tactic.Module.NF.eq_of_eval")) || o != e && fam(t, e) & ABEL != 0 { why(t, "abel-failed", p, o, &k) }
    t.l.dec.arith.failed.insert((xs[1], p));
    None
}

/// field_simp at an order: the factor that is canceled is written as a product.
fn cancel(t: &mut Tr, e: E) -> Option<(A, Sh, E)> {
    let ("Mathlib.Tactic.FieldSimp.le_eq_cancel_le" | "Mathlib.Tactic.FieldSimp.lt_eq_cancel_lt", xs) = parts(t, e)? else { return None };
    let n = xs.len();
    if !may(t, 1) || !may(t, 2) || fam(t, xs[n - 4]) & FIELD == 0 { return None }
    let (a, k) = (xs[0], known(t, xs[0], &[e]));
    let base = [a, k.field?, k.order?, k.strict?];
    let (mut h, mut factors) = (xs[n - 1], vec![]);
    while let Some(("Mathlib.Tactic.FieldSimp.NF.cons_pos", ys)) = parts(t, h) { let m = ys.len(); factors.push((int(t, ys[m - 5])?, ys[m - 4], ys[m - 3])); h = ys[m - 1] }
    let mut pos = t.cx.call("unit_pos", &[k.u], &base);
    for (r, x, hx) in factors.into_iter().rev() {
        let ty = t.cx.quiet(|c| c.infer(pos));
        let (l, (f, ys)) = (t.cx.spine(ty).1[3], parts(t, r)?);
        let Nat(i) = t.cx.n(ys[0]) else { return None };
        let m = t.cx.nats[i as usize].small()? + (f == "Int.negSucc") as u32;
        let m = lit(t, m);
        pos = t.cx.call(if f == "Int.negSucc" { "over_pos" } else { "times_pos" }, &[k.u], &[&base[..], &[l, x, pos, hx, m]].concat())
    }
    let key = t.site(e, "cancel")?;
    let ty = t.cx.quiet(|c| c.infer(pos));
    let mut ys = xs.clone();
    (ys[n - 4], ys[n - 1]) = (t.cx.spine(ty).1[3], pos);
    let head = t.cx.head(e);
    let r = t.cx.apps(head, &ys);
    let (x, s, p) = t.infer(r);
    log(t, "cancel");
    Some((t.mark(key, x), s, p))
}

/// An identity on ℕ: omega if it is linear, else over the native operations.
fn natural(t: &mut Tr, p: E, xs: &[E]) -> Option<(A, Sh, E)> {
    let mut rd = reader(xs[0], false, false, false);
    let (l, r) = (rd.exp(t, xs[1]), rd.exp(t, xs[2]));
    let flags = con(t, "Solver.Nf.plain", &[]);
    let goal = con(t, "Solver.equal", &[flags, l, r]);
    let w = t.cx.quiet(|c| c.bounded(3_000_000, |c| c.whnf(goal)))?;
    if !t.cx.is(w, "Bool.true") { return None }
    let (mut todo, mut linear, mut open) = (vec![l, r], true, false);
    while let Some(e) = todo.pop() { if let Some((f, ys)) = parts(t, e) {
        if ys.len() == 2 { let lits = [t.cx.is(ys[0], "Solver.Exp.lit"), t.cx.is(ys[1], "Solver.Exp.lit")]; open |= !lits[1]; linear &= f == "Solver.Exp.add" || f == "Solver.Exp.mul" && lits.contains(&true) }
        todo.extend(ys)
    } }
    let path = t.sh(Shape::Path);
    if linear && may(t, 3) { if let Some(key) = t.site(p, "omega") { let x = tactic_call(t, "omega", p, &[], &[], None, true); log(t, "omega-ring"); return Some((t.mark(key, x), path, p)) } }
    if !open { return None }
    let key = t.site(p, "ring-nat")?;
    let ys = ["nat_ops", "by_nat", "terms", "tt"].map(|n| t.l.o.global(n, ""));
    let x = t.l.o.raw("csimp $g ($g (reify $g) $g)", &ys);
    log(t, "ring-nat");
    Some((t.mark(key, x), path, p))
}

/// About the length of the solvers' own theorems among these names, which a proof keeps alive.
pub fn helpers(uses: &[String]) -> usize {
    uses.iter().filter_map(|n| crate::names::names().constant(n)).map(|c| match decl(c).kind { Kind::Thm(v) if aux(c) && inner(c).0 != 0 => 400 + 8 * env().size(v), _ => 0 }).sum()
}
/// A part of base/solve that only predicts, so it isn't translated.
pub fn predicts(c: Name) -> bool {
    ["TrRing", "TrLin", "TrField", "TrAbel", "TrLogic"].contains(&&*env().modules[decl(c).module as usize].name) && !["leibniz", "ite_cases", "times_pos", "over_pos", "unit_pos"].contains(&show(c))
}
/// A solver that takes what it proves from the goal: no let may hold it.
pub fn by_goal(g: &str) -> bool { ["linarith", "by_numbers", "by_numerals", "field_simp", "field_simp₀", "ring_using", "marked"].contains(&g) }
/// A theorem that omega, grind or abel has made: it is called, or replaced by a call, and never opened.
pub fn solver_made(c: Name) -> bool { aux(c) && inner(c).0 & (OMEGA | GRIND | ABEL) != 0 }
pub fn depth() -> u32 { IN_DATA.get() }
/// The proof's line opens an operation that a call of reify reads: the calls are to be sealed.
pub fn again(t: &mut Tr, items: &[level::ItemId]) -> bool {
    let m = &mut t.l.dec.arith;
    let more: Vec<Name> = items.iter().map(|&i| level::item_const(i).0).filter(|c| m.read.contains(c)).collect();
    if more.is_empty() { return false }
    m.opened.extend(more); m.entered = false; m.read.clear(); m.shut.clear(); m.failed.clear();
    true
}

/// What simp's linear arithmetic on ℕ and ℤ has proved.
fn normalized(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    let (f, _) = parts(t, e)?;
    if !(f.starts_with("Nat.Internal.Linear.") || f.starts_with("Int.Internal.Linear.") || f.starts_with("Nat.Simproc.")) || !may(t, 3) || !may(t, 6) { return None }
    let ("Eq", xs) = parts(t, p)? else { return None };
    if !matches!(t.cx.n(xs[0]), Sort(_)) || !readable(t, xs[1]) || !readable(t, xs[2]) || fam(t, p) != 0 { return None }
    by_cases(t, e, "omega", p, &[], &[], None, true)
}

/// a = b in a commutative monoid or group, with products.
fn products(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    let ("Eq", xs) = parts(t, p)? else { return None };
    if xs.len() != 3 || !may(t, 4) || weight(t, e) < 5 || t.l.dec.arith.failed.contains(&(xs[2], p)) { return None }
    if !xs[1..].iter().any(|&x| parts(t, x).is_some_and(|f| ["HMul.hMul", "HDiv.hDiv", "Inv.inv", "HPow.hPow"].contains(&f.0))) { return None }
    let o = opened(t, e);
    let (v, k) = (xs[0], known(t, xs[0], &[p, o]));
    let (group, z) = (k.mul_group.is_some(), t.cx.lzero());
    if let Some(inst) = k.mul_group.or(k.mul_monoid) { for weak in [true, false] {
        let numbers = con(t, if group { "Int" } else { "Nat" }, &[]);
        let mut rd = reader(numbers, weak, group, false);
        rd.vecs = Some((v, k.u, vec![]));
        let (l, r) = (rd.prod(t, xs[1], group), rd.prod(t, xs[2], group));
        let head = t.cx.call(if group { "by_comm_group" } else { "by_comm_monoid" }, &[k.u], &[v, inst, xs[1], xs[2]]);
        let Some(key) = t.site(p, if weak { "products" } else { "products-sealed" }) else { continue };
        if let Some((x, s, q)) = call(t, head, &rd, z, (l, r), (xs[1], xs[2]), false) { log(t, if weak { "products" } else { "products-sealed" }); return Some((t.mark(key, x), s, q)) }
    } }
    t.l.dec.arith.failed.insert((xs[2], p));
    None
}
/// linear_combination, where the goal reduces to nothing by the equations.
fn combination(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    let ("Mathlib.Tactic.LinearCombination.eq_of_eq" | "Mathlib.Tactic.LinearCombination.eq_of_add", xs) = parts(t, e)? else { return None };
    let ("Eq", ys) = parts(t, p)? else { return None };
    if !may(t, 2) { return None }
    let (mut todo, mut facts) = (vec![xs[xs.len() - 2]], vec![]);
    while let Some(x) = todo.pop() {
        match parts(t, x).map(|(f, zs)| (f.strip_prefix("Mathlib.Tactic.LinearCombination.").unwrap_or(f), zs)) {
            Some(("add_eq_eq" | "sub_eq_eq", zs)) => todo.extend(&zs[zs.len() - 2..]),
            Some(("mul_eq_const" | "div_eq_const" | "mul_const_eq" | "smul_const_eq", zs)) => todo.push(zs[zs.len() - 2]),
            Some(("neg_eq" | "eq_rearrange" | "Eq.symm", zs)) => todo.push(zs[zs.len() - 1]),
            Some(("Eq.refl" | "rfl", _)) => {}
            _ => if !facts.contains(&x) { facts.push(x) },
        }
    }
    let k = known(t, ys[0], &[p, e]);
    settle(t, e, ys[0], &k, &facts, p)
}

/// Terms as a graph for congruence closure. Instances count as one where they agree, proofs always.
#[derive(Default)]
struct Terms { ids: Map<E, usize>, kids: Vec<Vec<usize>>, made: Vec<Option<(Name, usize)>>, insts: Vec<E> }
impl Terms {
    fn of(&mut self, t: &mut Tr, e: E) -> usize {
        if let Some(&i) = self.ids.get(&e) { return i }
        deep();
        let (h, xs) = t.cx.spine(e);
        let (mut kids, mut made) = (vec![], None);
        if !xs.is_empty() && t.cx.loose(e) == 0 {
            let bs = if let Const(c, _) = t.cx.n(h) { if let Kind::Ctor { params, .. } = decl(c).kind { made = Some((c, params)) } env().binders(decl(c).ty) } else { vec![] };
            kids.push(self.of(t, h));
            for (k, &x) in xs.iter().enumerate() {
                let x = if t.cx.is_proof(x) { con(t, "True", &[]) } else if bs.get(k).is_some_and(|b| b.1 == Bi::Inst) {
                    match (0..self.insts.len()).find(|&i| t.cx.quiet(|c| c.infer(self.insts[i])) == t.cx.quiet(|c| c.infer(x)) && alike(t, self.insts[i], x, 3000)) { Some(i) => self.insts[i], None => { self.insts.push(x); x } }
                } else { x };
                if self.insts.contains(&x) && !self.ids.contains_key(&x) { self.kids.push(vec![]); self.made.push(None); self.ids.insert(x, self.kids.len() - 1); }
                kids.push(self.of(t, x))
            }
        } else if let Const(c, _) = t.cx.n(e) { if let Kind::Ctor { .. } = decl(c).kind { made = Some((c, 0)) } }
        self.kids.push(kids); self.made.push(made);
        self.ids.insert(e, self.kids.len() - 1);
        self.kids.len() - 1
    }
    /// Do the equations that hold clash with the rest? An atom is a pair of terms, or a term and no other.
    fn clash(&self, atoms: &[(usize, Option<usize>)], v: &[Option<bool>]) -> bool {
        let mut up: Vec<usize> = (0..self.kids.len()).collect();
        fn root(up: &mut [usize], mut i: usize) -> usize { while up[i] != i { up[i] = up[up[i]]; i = up[i] } i }
        for (a, x) in atoms.iter().zip(v) { if let ((i, Some(j)), Some(true)) = (*a, x) { let (i, j) = (root(&mut up, i), root(&mut up, j)); up[i] = j } }
        loop {
            let (mut seen, mut heads, mut more): (Map<Vec<usize>, usize>, Map<usize, usize>, bool) = Default::default();
            for i in 0..self.kids.len() {
                if !self.kids[i].is_empty() {
                    let key: Vec<usize> = self.kids[i].iter().map(|&k| root(&mut up, k)).collect();
                    let (a, b) = (*seen.entry(key).or_insert(i), i);
                    let (a, b) = (root(&mut up, a), root(&mut up, b));
                    if a != b { up[a] = b; more = true }
                }
                if let Some((c, n)) = self.made[i] {
                    let j = *heads.entry(root(&mut up, i)).or_insert(i);
                    if self.made[j].unwrap().0 != c { return true }
                    for (&x, &y) in self.kids[i].iter().zip(&self.kids[j]).skip(n + 1) { let (x, y) = (root(&mut up, x), root(&mut up, y)); if x != y { up[x] = y; more = true } }
                }
            }
            if !more { break }
        }
        let mut told: Map<usize, bool> = Map::default();
        atoms.iter().zip(v).any(|(a, x)| match (*a, *x) {
            ((i, Some(j)), Some(false)) => root(&mut up, i) == root(&mut up, j),
            ((i, None), Some(b)) => *told.entry(root(&mut up, i)).or_insert(b) != b,
            _ => false,
        })
    }
}
/// p follows from some of the facts by the connectives and the laws of equality: these facts.
fn congruent(t: &mut Tr, facts: &[(E, E)], p: E) -> Option<Vec<(E, E)>> {
    let mut atoms = vec![];
    let g = formula(t, &mut atoms, p);
    let fs: Vec<Fm> = facts.iter().map(|f| formula(t, &mut atoms, f.1)).collect();
    if atoms.len() > 40 || facts.len() > 70 || t.l.dec.arith.spent > FUEL { return None }
    t.l.dec.arith.spent += 20_000 * facts.len() as u64;
    let mut ts = Terms::default();
    let pairs: Vec<(usize, Option<usize>)> = atoms.iter().map(|&a| match parts(t, a) { Some(("Eq", xs)) if xs.len() == 3 => (ts.of(t, xs[1]), Some(ts.of(t, xs[2]))), _ => (ts.of(t, a), None) }).collect();
    if ts.kids.len() > 600 { return None }
    fn go(g: &Fm, fs: &[&Fm], v: &mut Vec<Option<bool>>, left: &mut u32, clash: &dyn Fn(&[Option<bool>]) -> bool) -> bool {
        let mut wait = match holds(g, v) { Ok(true) => return true, Ok(false) => None, Err(i) => Some(i) };
        for f in fs { match holds(f, v) { Ok(false) => return true, Err(i) => { wait.get_or_insert(i); } _ => {} } }
        if clash(v) { return true }
        let Some(i) = wait.filter(|_| *left > 0) else { return false };
        *left -= 1;
        let r = [true, false].into_iter().all(|b| { v[i] = Some(b); go(g, fs, v, left, clash) });
        v[i] = None;
        r
    }
    let valid = |on: &[bool]| go(&g, &fs.iter().zip(on).filter(|x| *x.1).map(|x| x.0).collect::<Vec<_>>(), &mut vec![None; pairs.len()], &mut (200_000 / (ts.kids.len() as u32 + 100)), &|v| ts.clash(&pairs, v));
    let mut on = vec![true; fs.len()];
    if !valid(&on) { return None }
    for i in (0..on.len()).rev() { on[i] = false; on[i] = !valid(&on) }
    Some(facts.iter().zip(&on).filter(|x| *x.1).map(|x| *x.0).collect())
}

/// The modules of the library's SolverAdapter, through which the calls go to antt's lib/solver, with their names.
pub const ADAPTER: [(&str, &str); 17] = [("Orders", "by_order by_order₀ in_partial in_preorder points"), ("LinearOrders", "in_linear"), ("Lattices", "in_sup in_inf in_lattice"), ("Plain", "by_default"), ("Shut", "marked mark retag sealed Mode"), ("Syntax", "sealing"), ("Decimals", "decimal_div decimal_mul rat_decimals"), ("Numerals", "by_numerals over_semiring over_semifield"), ("Ring", "by_semiring by_ring by_nat by_nat'"), ("Field", "by_field by_field' by_semifield by_semifield'"),
    ("Abel", "by_abel by_abel_monoid by_comm_group by_comm_monoid vectors"), ("Module", "by_semimodule by_module by_vectors"),
    ("Order", "linarith by_numbers over_field over_ring over_int ◌✕◌"), ("FieldSimp", "field_simp field_simp₀ in_field in_field' in_semifield in_semifield'"), ("Equations", "ring_using in_ring"),
    ("Logic", "tauto by_tauto prop"), ("Reading", "terms found ◌⨾◌")];
pub const SIGS: &str = "instance abbrev pub by_default : Mode
pub linarith {ℓ μ} : ⦃md : Mode⦄ (h : Facts) (q : Read) (c : Found) → Passes → G
pub by_numbers {ℓ μ} : ⦃md : Mode⦄ (h : Facts) (q : Read) → Passes → G
pub by_numerals {ℓ μ} : ⦃md : Mode⦄ (h : Facts) (q : Read) → Passes → G
pub field_simp {ℓ} : ⦃md : Mode⦄ (h : Facts) (q : Read) (c : Found) → Passes → G
pub field_simp₀ {ℓ} : ⦃md : Mode⦄ (h : Facts) (q : Read) → Passes → G
pub ring_using {ℓ} : ⦃md : Mode⦄ (h : Facts) (q : Read) (c : Found) → Passes → G
pub by_semiring {u} : {R : Type u} ⦃cR : Coded R⦄ ⦃md : Mode⦄ ⦃c : CommSemiring R⦄ {s t : R} (q : Read) → Agree → s ≡ t
pub by_ring {u} : {R : Type u} ⦃cR : Coded R⦄ ⦃md : Mode⦄ ⦃c : CommRing R⦄ {s t : R} (q : Read) → Agree → s ≡ t
pub by_field {u} : {K : Type u} ⦃cK : Coded K⦄ ⦃md : Mode⦄ ⦃c : Field K⦄ ⦃z : CharZero K⦄ {s t : K} (q : Read) → Agree → s ≡ t
pub by_field' {u} : {K : Type u} ⦃cK : Coded K⦄ ⦃md : Mode⦄ ⦃c : Field K⦄ {s t : K} (q : Read) → Agree → s ≡ t
pub by_semifield {u} : {K : Type u} ⦃cK : Coded K⦄ ⦃md : Mode⦄ ⦃c : Semifield K⦄ ⦃z : CharZero K⦄ {s t : K} (q : Read) → Agree → s ≡ t
pub by_semifield' {u} : {K : Type u} ⦃cK : Coded K⦄ ⦃md : Mode⦄ ⦃c : Semifield K⦄ {s t : K} (q : Read) → Agree → s ≡ t
pub by_abel {v} : {M : Type v} ⦃cM : Coded M⦄ ⦃md : Mode⦄ ⦃g : AddCommGroup M⦄ {s t : M} (q : Read) → Agree → s ≡ t
pub by_abel_monoid {v} : {M : Type v} ⦃cM : Coded M⦄ ⦃md : Mode⦄ ⦃m : AddCommMonoid M⦄ {s t : M} (q : Read) → Agree → s ≡ t
pub by_comm_group {v} : {M : Type v} ⦃cM : Coded M⦄ ⦃md : Mode⦄ ⦃g : CommGroup M⦄ {s t : M} (q : Read) → Agree → s ≡ t
pub by_comm_monoid {v} : {M : Type v} ⦃cM : Coded M⦄ ⦃md : Mode⦄ ⦃m : CommMonoid M⦄ {s t : M} (q : Read) → Agree → s ≡ t
pub by_semimodule {u v} : ⦃md : Mode⦄ (R : Type u) ⦃cR : Coded R⦄ {M : Type v} ⦃cM : Coded M⦄ ⦃r : CommSemiring R⦄ ⦃m : AddCommMonoid M⦄ ⦃w : Module R M⦄ {s t : M} (q : Read) → Agree → s ≡ t
pub by_module {u v} : ⦃md : Mode⦄ (R : Type u) ⦃cR : Coded R⦄ {M : Type v} ⦃cM : Coded M⦄ ⦃r : CommRing R⦄ ⦃g : AddCommGroup M⦄ ⦃w : Module R M⦄ {s t : M} (q : Read) → Agree → s ≡ t
pub by_vectors {u v} : ⦃md : Mode⦄ (K : Type u) ⦃cK : Coded K⦄ {M : Type v} ⦃cM : Coded M⦄ ⦃f : Field K⦄ ⦃z : CharZero K⦄ ⦃g : AddCommGroup M⦄ ⦃w : Module K M⦄ {s t : M} (q : Read) → Agree → s ≡ t
pub over_ring {u} : (R : Type u) ⦃cR : Coded R⦄ ⦃c : CommRing R⦄ ⦃o : LinearOrder R⦄ ⦃s : IsStrictOrderedRing R⦄ → Facts
pub over_field {u} : (K : Type u) ⦃cK : Coded K⦄ ⦃c : Field K⦄ ⦃o : LinearOrder K⦄ ⦃s : IsStrictOrderedRing K⦄ → Facts
pub in_field {u} : (K : Type u) ⦃cK : Coded K⦄ ⦃c : Field K⦄ ⦃z : CharZero K⦄ → Facts
pub in_field' {u} : (K : Type u) ⦃cK : Coded K⦄ ⦃c : Field K⦄ → Facts
pub in_ring {u} : (R : Type u) ⦃cR : Coded R⦄ ⦃c : CommRing R⦄ → Facts
pub in_semifield {u} : (K : Type u) ⦃cK : Coded K⦄ ⦃c : Semifield K⦄ ⦃z : CharZero K⦄ → Facts
pub in_semifield' {u} : (K : Type u) ⦃cK : Coded K⦄ ⦃c : Semifield K⦄ → Facts
pub over_semiring {u} : (R : Type u) ⦃cR : Coded R⦄ ⦃s : Semiring R⦄ ⦃o : PartialOrder R⦄ ⦃h : IsStrictOrderedRing R⦄ → Facts
pub over_semifield {u} : (K : Type u) ⦃cK : Coded K⦄ ⦃c : Semifield K⦄ ⦃o : LinearOrder K⦄ ⦃h : IsStrictOrderedRing K⦄ → Facts
pub by_nat' : ⦃md : Mode⦄ {s t : ℕ} (q : Read) → Agree → s ≡ t
pub in_preorder {u} : {α : Type u} ⦃cα : Coded α⦄ ⦃o : Preorder α⦄ → α → Over
pub in_partial {u} : {α : Type u} ⦃cα : Coded α⦄ ⦃o : PartialOrder α⦄ → α → Over
pub in_linear {u} : {α : Type u} ⦃cα : Coded α⦄ ⦃o : LinearOrder α⦄ → α → Over
pub in_sup {u} : {α : Type u} ⦃cα : Coded α⦄ ⦃o : SemilatticeSup α⦄ → α → Over
pub in_inf {u} : {α : Type u} ⦃cα : Coded α⦄ ⦃o : SemilatticeInf α⦄ → α → Over
pub in_lattice {u} : {α : Type u} ⦃cα : Coded α⦄ ⦃o : Lattice α⦄ → α → Over
pub by_order {u} : {α : Type u} (S : Over α) {H G : Ω} → El H → (q : Read) → Follows → El G
pub by_order₀ {u} : {α : Type u} (S : Over α) {G : Ω} (q : Read) → Follows → El G
pub tauto : {H G : Ω} → El H → (q : Read) → Follows → El G
pub by_tauto : {G : Ω} (q : Read) → Follows → El G
";
fn library(t: &mut Tr, head: E, rd: &Reader) -> Option<(A, Sh, E)> {
    let (name, xs) = parts(t, head)?;
    let laws = if !rd.decimal { None } else if t.cx.is(rd.a, "Rat") { let g = t.l.o.global("rat_decimals", ""); Some(t.l.o.raw("i$g", &[g])) } else {
        let k = t.ty(rd.a); let ys = [t.l.o.global("decimal_div", ""), k, t.l.o.global("decimal_mul", ""), k]; Some(t.l.o.raw("i($g $ , $g $)", &ys)) };
    let (x, s, p) = called(t, name, &xs, head, rd, laws)?;
    Some((match laws { Some(w) if mentions(t, &[p], |s| s == "OfScientific.ofScientific") => t.l.o.raw("csimp $, $", &[w, x]), _ => x }, s, p))
}
fn called(t: &mut Tr, name: &str, xs: &[E], head: E, rd: &Reader, laws: Option<A>) -> Option<(A, Sh, E)> {
    let sealed = !rd.weak;
    let mode = t.l.o.global(if sealed { "sealed" } else { "by_default" }, "");
    let marked = |t: &mut Tr, x: A| if sealed { let ys = [t.l.o.global("marked", ""), t.l.o.global("sealing", ""), x]; t.l.o.raw("c$g (simp $g $)", &ys) } else { x };
    let sig = { let Const(c, ls) = t.cx.n(t.cx.head(head)) else { return None }; let ty = t.cx.const_type(c, ls); (t.use_sig(c, ls).1, ty) };
    // the arguments, as the theorem of base/solve takes them
    let (mut ty, mut args) = (sig.1, vec![]);
    for (i, q) in sig.0.params.iter().enumerate().take(xs.len()) {
        let Pi(d, b) = t.cx.n(ty) else { return None };
        let d = t.cx.inst(d, &xs[..i]);
        ty = b;
        args.push(match q.kind { PK::Type { .. } => t.ty(xs[i]), PK::Proof(s) if q.mode == Mode::Inst => t.check(xs[i], d, s), PK::Proof(_) => NONE, PK::Data => t.data_arg(xs[i], d) })
    }
    let word = |t: &mut Tr, n: &str| t.l.o.global(n, "");
    let read = |t: &mut Tr, n: &str| { let g = t.l.o.global(n, ""); t.l.o.raw("creify $g", &[g]) };
    let tt = t.l.o.global("tt", "0");
    let typed = |t: &mut Tr, n: &str, labels: &str, from: &[usize], types: &[E]| {
        let l = types.iter().map(|&a| t.alev(a)).collect::<Vec<_>>().join(", ");
        let (mut r, mut k) = (vec![], 0);
        for w in labels.split(' ') { if w == "⦃md" { r.push((w, mode)) } else if sealed && (w == "{s" || w == "{t") {} else if let Some(i) = w.strip_prefix("⦃c").filter(|x| !x.is_empty()).and_then(|x| types.get((x == "M" && types.len() > 1) as usize)) { r.push((w, t.code(*i))) } else { r.push((if w == "_" { "" } else { w }, args[from[k]])); k += 1 } }
        t.at(n, &l, &r)
    };
    let path = t.sh(Shape::Path);
    let equation = |t: &mut Tr, f: A, by: &str, a: E| { let (q, n, u) = (read(t, by), xs.len(), t.cx.sort_of(a)); let p = t.cx.call("Eq", &[u], &[a, xs[n - 2], xs[n - 1]]); let x = t.l.o.apps(f, &[q, tt]); Some((marked(t, x), path, p)) };
    let facts = |t: &mut Tr, mut f: A, x: Option<E>| {
        fn one(t: &mut Tr, x: E, p: E) -> A {
            if let Some(("TrBase.times", ys)) = parts(t, x) { let r = [one(t, ys[2], ys[0]), one(t, ys[3], ys[1])]; return t.l.o.call("◌✕◌", "", &r) }
            let s = t.shape_of(p, Style::Native, false);
            let y = t.check(x, p, s);
            if t.l.o.inferable(y) { y } else { let u = t.form_ty(s, p); t.l.o.mk(AN::Ann(u, y)) }
        }
        let mut x = x.filter(|&x| !t.cx.is(x, "True.intro"));
        while let Some(e) = x {
            let (y, p) = match parts(t, e) { Some(("TrBase.both", ys)) => { x = Some(ys[3]); (ys[2], ys[0]) } _ => { x = None; let p = t.cx.quiet(|c| c.infer(e)); (e, t.cx.head_beta(p)) } };
            let y = one(t, y, p);
            let y = match laws { Some(w) if mentions(t, &[p], |s| s == "OfScientific.ofScientific") => t.l.o.raw("isimp $, at $", &[w, y]), _ => y };
            f = t.l.o.call("◌⨾◌", "", &[f, y])
        }
        f
    };
    let a = xs[0];
    match name {
        "by_semiring" if t.cx.is(a, "Nat") => { let f = t.at("by_nat'", "", &[("⦃md", mode), ("{s", args[2]), ("{t", args[3])][..if sealed { 1 } else { 3 }]); equation(t, f, "terms", a) }
        "by_semiring" | "by_ring" => { let f = typed(t, name, "{R ⦃cR ⦃md ⦃c {s {t", &[0, 1, 2, 3], &[a]); equation(t, f, "terms", a) }
        "by_field'" | "by_semifield'" => { let f = typed(t, name, "{K ⦃cK ⦃md ⦃c {s {t", &[0, 1, 2, 3], &[a]); equation(t, f, "terms", a) }
        "by_field" | "by_semifield" => { let f = typed(t, name, "{K ⦃cK ⦃md ⦃c ⦃z {s {t", &[0, 1, 2, 3, 4], &[a]); equation(t, f, "terms", a) }
        "by_abel" | "by_comm_group" => { let f = typed(t, name, "{M ⦃cM ⦃md ⦃g {s {t", &[0, 1, 2, 3], &[a]); equation(t, f, "vectors", a) }
        "by_abel_monoid" | "by_comm_monoid" => { let f = typed(t, name, "{M ⦃cM ⦃md ⦃m {s {t", &[0, 1, 2, 3], &[a]); equation(t, f, "vectors", a) }
        "by_semimodule" => { let f = typed(t, name, "⦃md _ ⦃cR {M ⦃cM ⦃r ⦃m ⦃w {s {t", &[0, 1, 2, 3, 4, 5, 6], &xs[..2]); equation(t, f, "vectors", xs[1]) }
        "by_module" => { let f = typed(t, name, "⦃md _ ⦃cR {M ⦃cM ⦃r ⦃g ⦃w {s {t", &[0, 1, 2, 3, 4, 5, 6], &xs[..2]); equation(t, f, "vectors", xs[1]) }
        "by_vectors" => { let f = typed(t, name, "⦃md _ ⦃cK {M ⦃cM ⦃f ⦃z ⦃g ⦃w {s {t", &[0, 1, 2, 3, 4, 5, 6, 7], &xs[..2]); equation(t, f, "vectors", xs[1]) }
        "tauto" => { let (x, f) = (t.check(xs[2], xs[0], EL), t.at(name, "", &[("{H", args[0]), ("{G", args[1])])); let q = read(t, "prop"); Some((t.l.o.apps(f, &[x, q, tt]), EL, xs[1])) }
        "by_tauto" => { let (f, q) = (t.at(name, "", &[("{G", args[0])]), read(t, "prop")); Some((t.l.o.apps(f, &[q, tt]), EL, xs[0])) }
        _ => {
            let n = xs.len();
            let (by, over, g, x) = match name {
                "linarith" | "linarith_ring" | "by_numbers" | "by_numbers_ring" => {
                    let over = if t.cx.is(a, "Int") { word(t, "over_int") } else if rd.field { typed(t, "over_field", "_ ⦃cK ⦃c ⦃o ⦃s", &[0, 1, 2, 3], &[a]) } else { typed(t, "over_ring", "_ ⦃cR ⦃c ⦃o ⦃s", &[0, 1, 2, 3], &[a]) };
                    if name.starts_with("by_") { ("by_numbers", over, xs[n - 1], None) } else { ("linarith", over, xs[n - 2], Some(xs[n - 1])) }
                }
                "field_norm" => ("field_simp", typed(t, "in_field", "_ ⦃cK ⦃c ⦃z", &[0, 1, 2], &[a]), xs[n - 1], None),
                "field_simp₀" => ("field_simp", typed(t, "in_field", "_ ⦃cK ⦃c ⦃z", &[0, 1, 2], &[a]), xs[n - 2], Some(xs[n - 1])),
                "field_simp'" => ("field_simp", typed(t, "in_field'", "_ ⦃cK ⦃c", &[0, 1], &[a]), xs[n - 2], Some(xs[n - 1])),
                "ring_using" => ("ring_using", typed(t, "in_ring", "_ ⦃cR ⦃c", &[0, 1], &[a]), xs[n - 2], Some(xs[n - 1])),
                _ => return None,
            };
            let h = if sealed && x.is_some_and(|x| !t.cx.is(x, "True.intro")) {
                let o = t.l.o.new_var("o", 2 * t.cx.above(&[head]));
                let ov = t.l.o.var(o);
                let ys = [word(t, "sealing"), word(t, "mark"), facts(t, ov, x)];
                let r = t.l.o.raw("csimp $g at ($g $)", &ys);
                let r = t.l.o.lam(o, r);
                t.l.o.call("retag", "", &[over, r])
            } else { facts(t, over, x) };
            let (q, found, f) = (read(t, "terms"), word(t, "found"), t.at(by, "", &[("⦃md", mode)]));
            let r = if by == "by_numbers" { t.l.o.apps(f, &[h, q, tt]) } else { t.l.o.apps(f, &[h, q, found, tt]) };
            let r = if sealed { marked(t, r) } else { t.l.o.raw("c$,", &[r]) };
            match parts(t, g) {
                Some(("Eq", ys)) if matches!(t.cx.n(ys[0]), Sort(_)) => {
                    let (e, iff) = (con(t, "propext", &ys[1..]), con(t, "Iff", &ys[1..]));
                    let (f, sh, _) = t.infer(e);
                    let Shape::Pi(Some(d), c) = t.shape(sh) else { return None };
                    let s = t.shape_of(iff, Style::Native, false);
                    let r = t.coerce(r, s, iff, d, iff);
                    Some((t.l.o.app(f, r), c, g))
                }
                _ => Some((r, t.shape_of(g, Style::Native, false), g)),
            }
        }
    }
}

/// An order between numerals of an ordered semiring or semifield.
fn numerals(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    let xs = t.cx.spine(p).1;
    let (a, k) = (xs[0], known(t, xs[0], &[p, e]));
    let mut rd = reader(a, true, false, k.semifield.is_some());
    let r = rd.fact(t, p)?;
    if !rd.atoms.is_empty() || !rd.exps.is_empty() || rd.decimal { return None }
    let (yes, l) = (con(t, "Bool.true", &[]), con(t, "Solver.Fact.yes", &[]));
    let flags = con(t, "Solver.Flags.mk", &[yes, yes, yes]);
    let test = con(t, "Solver.follows", &[flags, l, r]);
    if t.cx.quiet(|c| c.bounded(300_000, |c| c.whnf(test))) != Some(yes) { return None }
    let key = t.site(p, "numerals")?;
    let (l, ty, c, strict) = (t.alev(a), t.ty(a), t.code(a), k.strict?);
    let q = t.cx.quiet(|c| c.infer(strict));
    let (ys, h) = (t.cx.spine(q).1, t.infer(strict).0);
    let over = if rd.inverse { let r = [("", ty), ("⦃cK", c), ("⦃c", t.val(k.semifield?)), ("⦃o", t.val(k.order?)), ("⦃h", h)]; t.at("over_semifield", &l, &r) }
        else { let r = [("", ty), ("⦃cR", c), ("⦃s", t.val(ys[1])), ("⦃o", t.val(ys[2])), ("⦃h", h)]; t.at("over_semiring", &l, &r) };
    let g = t.l.o.global("terms", "");
    let r = [over, t.l.o.raw("creify $g", &[g]), t.l.o.global("tt", "0")];
    let md = t.l.o.global("by_default", "");
    let f = t.at("by_numerals", "", &[("⦃md", md)]);
    let r = t.l.o.apps(f, &r);
    let r = t.l.o.raw("c$,", &[r]);
    log(t, "numerals");
    Some((t.mark(key, r), t.shape_of(p, Style::Native, false), p))
}
/// field_simp in a semifield, which base/solve doesn't predict.
fn crossing(t: &mut Tr, e: E, p: E, a: E, f: E, k: &Known) -> Option<(A, Sh, E)> {
    const CANCEL: &str = "Mathlib.Tactic.FieldSimp.eq_eq_cancel_eq";
    let (tree, more) = match parts(t, e)? {
        ("Eq.mpr" | "Eq.mp", ys) if ys.len() == 4 => (match parts(t, ys[2]) { Some(("id", zs)) if zs.len() == 2 => zs[1], _ => ys[2] }, Some(ys[3])),
        ("of_eq_true", ys) => (match parts(t, ys[1])? { ("Eq.trans", zs) if t.cx.is(zs[5], "eq_self") => zs[4], _ => return None }, None),
        _ => return None,
    };
    if !t.cx.is(tree, CANCEL) || !rewrites(t, tree, a).is_empty() || !matches!(parts(t, p), Some(("Eq", ys)) if ys[0] == a) { return None }
    let key = t.site(e, "crossing")?;
    let mut facts = units(t, tree, a);
    // what is left may close by ring, and is then no fact
    if let Some(x) = more.filter(|&x| !t.cx.is(x, "Mathlib.Tactic.Ring.of_eq") && !t.cx.is(x, "Eq.refl")) { facts.push(x) }
    let (l, ty, c, s) = (t.alev(a), t.ty(a), t.code(a), t.val(f));
    let mut h = match k.char0 { Some(z) => { let z = t.infer(z).0; t.at("in_semifield", &l, &[("", ty), ("⦃cK", c), ("⦃c", s), ("⦃z", z)]) } None => t.at("in_semifield'", &l, &[("", ty), ("⦃cK", c), ("⦃c", s)]) };
    for x in facts {
        let q = t.cx.quiet(|c| c.infer(x));
        let s = t.shape_of(q, Style::Native, false);
        let y = t.check(x, q, s);
        let y = if t.l.o.inferable(y) { y } else { let u = t.form_ty(s, q); t.l.o.mk(AN::Ann(u, y)) };
        h = t.l.o.call("◌⨾◌", "", &[h, y])
    }
    let g = t.l.o.global("terms", "");
    let r = [h, t.l.o.raw("creify $g", &[g]), t.l.o.global("tt", "0")];
    let md = t.l.o.global("by_default", "");
    let f = t.at("field_simp₀", "", &[("⦃md", md)]);
    let r = t.l.o.apps(f, &r);
    let r = t.l.o.raw("c$,", &[r]);
    log(t, "crossing");
    Some((t.mark(key, r), t.sh(Shape::Path), p))
}

/// A sum of unknowns, with the constant last. As a constraint it is at least zero.
type Row = Vec<i128>;
/// Linear arithmetic on ℕ and ℤ as omega reads it, to foresee its answer.
#[derive(Default)]
struct Sums { terms: Vec<E>, always: Vec<Row>, either: Vec<[Vec<Row>; 2]> }
const WIDE: usize = 24;
fn plus(a: &Row, k: i128, b: &Row) -> Row { a.iter().zip(b).map(|(x, y)| x + k * y).collect() }
impl Sums {
    fn unit(i: usize, k: i128) -> Row { let mut r = vec![0; WIDE + 1]; r[i] = k; r }
    fn of(&mut self, t: &mut Tr, e: E) -> Option<Row> {
        let e = plainer(t, e);
        let small = |t: &Tr, x: E| numeral(t, x).and_then(|n| if let Nat(i) = t.cx.n(n) { t.cx.nats[i as usize].small() } else { None }).map(|n| n as i128);
        if let Some(n) = small(t, e) { return Some(Sums::unit(WIDE, n)) }
        let zero = Sums::unit(0, 0);
        let (f, xs) = parts(t, e).unwrap_or(("", vec![]));
        let (n, nat) = (xs.len(), xs.first().is_some_and(|&x| t.cx.is(x, "Nat")));
        match (f, n) {
            ("HAdd.hAdd", 6) => return Some(plus(&self.of(t, xs[4])?, 1, &self.of(t, xs[5])?)),
            ("HSub.hSub", 6) if !nat => return Some(plus(&self.of(t, xs[4])?, -1, &self.of(t, xs[5])?)),
            ("Neg.neg", 3) => return Some(plus(&zero, -1, &self.of(t, xs[2])?)),
            ("Nat.succ", 1) => return Some(plus(&self.of(t, xs[0])?, 1, &Sums::unit(WIDE, 1))),
            ("Nat.cast", 3) if t.cx.is(xs[0], "Int") => return self.of(t, xs[2]),
            ("Int.ofNat", 1) => return self.of(t, xs[0]),
            ("HMul.hMul", 6) => { let (a, b) = (self.of(t, xs[4])?, self.of(t, xs[5])?); for (a, b) in [(&a, &b), (&b, &a)] { if a[..WIDE].iter().all(|&x| x == 0) { return Some(plus(&zero, a[WIDE], b)) } } }
            _ => {}
        }
        if let Some(i) = (0..self.terms.len()).find(|&i| { let x = self.terms[i]; x == e || t.cx.head_const(x).is_some() && t.cx.head_const(x) == t.cx.head_const(e) && alike(t, x, e, 1500) }) { return Some(Sums::unit(i, 1)) }
        if self.terms.len() >= WIDE - 1 { return None }
        self.terms.push(e);
        let me = Sums::unit(self.terms.len() - 1, 1);
        let ty = t.cx.quiet(|c| c.infer(e));
        if t.cx.is(ty, "Nat") { self.always.push(me.clone()) }
        let same = |a: &Row, b: &Row| [plus(a, -1, b), plus(b, -1, a)];
        match (f, n) {
            ("HSub.hSub", 6) => { let d = plus(&self.of(t, xs[4])?, -1, &self.of(t, xs[5])?); self.either.push([same(&me, &d).to_vec(), vec![plus(&zero, -1, &d), plus(&zero, -1, &me)]]) }
            ("Max.max" | "Min.min", 4) => { let (mut a, mut b) = (self.of(t, xs[2])?, self.of(t, xs[3])?); if f == "Min.min" { std::mem::swap(&mut a, &mut b) }
                let d = plus(&b, -1, &a); let (x, y) = if f == "Max.max" { (&b, &a) } else { (&a, &b) }; let d = if f == "Max.max" { d } else { plus(&zero, -1, &d) };
                let (x, y) = if f == "Max.max" { (x, y) } else { (y, x) };
                self.either.push([[&same(&me, x)[..], &[d.clone()]].concat(), [&same(&me, y)[..], &[plus(&zero, -1, &d)]].concat()]) }
            ("Int.toNat", 1) => { let a = self.of(t, xs[0])?; self.either.push([same(&me, &a).to_vec(), vec![plus(&zero, -1, &a), plus(&zero, -1, &me)]]) }
            ("Int.natAbs", 1) => { let a = self.of(t, xs[0])?; let b = plus(&zero, -1, &a); self.either.push([same(&me, &a).to_vec(), same(&me, &b).to_vec()]) }
            ("HDiv.hDiv" | "HMod.hMod", 6) => if let Some(k) = small(t, xs[5]).filter(|&k| k > 0) {
                let a = self.of(t, xs[4])?;
                let r = if f == "HDiv.hDiv" { plus(&a, -k, &me) } else { let q = t.cx.local(t.cx.above(&[e]) + self.terms.len() as u32, ty, 0); self.terms.push(q); let q = Sums::unit(self.terms.len() - 1, 1); self.always.extend(same(&a, &plus(&me, k, &q))); me };
                for j in 0..if k <= 4 { k - 1 } else { 0 } { let d = plus(&r, -j, &Sums::unit(WIDE, 1)); self.either.push([vec![plus(&zero, -1, &d)], vec![plus(&d, -1, &Sums::unit(WIDE, 1))]]) }
                self.always.extend([plus(&Sums::unit(WIDE, k - 1), -1, &r), r])
            },
            _ => {}
        }
        Some(Sums::unit(self.terms.iter().position(|&x| x == e)?, 1))
    }
    /// No integers satisfy the rows, as elimination with rounding finds.
    fn empty(mut rows: Vec<Row>) -> bool {
        loop {
            for r in &mut rows { let g = r[..WIDE].iter().fold(0i128, |g, &x| { let (mut a, mut b) = (g, x.abs()); while b != 0 { (a, b) = (b, a % b) } a }); if g > 1 { for x in &mut r[..WIDE] { *x /= g } r[WIDE] = r[WIDE].div_euclid(g) } }
            if rows.iter().any(|r| r[..WIDE].iter().all(|&x| x == 0) && r[WIDE] < 0) { return true }
            rows.retain(|r| r[..WIDE].iter().any(|&x| x != 0)); rows.sort(); rows.dedup();
            // an equation with a coefficient 1 is solved, which loses nothing
            let solved = rows.iter().find_map(|r| { let i = r[..WIDE].iter().position(|x| x.abs() == 1)?; rows.binary_search(&r.iter().map(|x| -x).collect()).is_ok().then(|| (r.clone(), i)) });
            if let Some((e, i)) = solved { rows = rows.iter().map(|r| plus(r, -r[i] * e[i], &e)).collect(); continue }
            let cost = |i: usize| { let (p, n) = (rows.iter().filter(|r| r[i] > 0).count(), rows.iter().filter(|r| r[i] < 0).count()); (p + n > 0).then_some(p * n) };
            let Some(i) = (0..WIDE).filter(|&i| cost(i).is_some()).min_by_key(|&i| cost(i)) else { return false };
            if cost(i) > Some(400) || rows.iter().flatten().any(|x| x.abs() > 1 << 40) { return false }
            let mut next: Vec<Row> = rows.iter().filter(|r| r[i] == 0).cloned().collect();
            for p in rows.iter().filter(|r| r[i] > 0) { for n in rows.iter().filter(|r| r[i] < 0) { next.push(p.iter().zip(n).map(|(x, y)| -n[i] * x + p[i] * y).collect()) } }
            rows = next
        }
    }
    fn refutes(rows: Vec<Row>, cases: &[[Vec<Row>; 2]], left: &mut u32) -> bool {
        if Sums::empty(rows.clone()) { return true }
        let Some((c, rest)) = cases.split_first().filter(|_| *left > 0) else { return false };
        *left -= 1;
        c.iter().all(|x| Sums::refutes([&rows[..], x].concat(), rest, left))
    }
}
/// p follows from some of the facts by the connectives and linear arithmetic: omega, with these facts.
fn counted(t: &mut Tr, site: E, facts: &[(E, E)], p: E, bound: Option<E>, most: usize) -> Option<(A, Sh, E)> {
    if facts.len() > 60 || t.l.dec.arith.spent > FUEL { return None }
    t.l.dec.arith.spent += 30_000 * (facts.len() as u64 + 1);
    let (mut atoms, mut facts) = (vec![], facts.to_vec());
    for q in facts.iter().map(|f| f.1).chain([p]).collect::<Vec<_>>() { formula(t, &mut atoms, q); }
    for x in by_equations(t, &atoms.iter().copied().collect::<Vec<_>>()) { let q = t.cx.quiet(|c| c.infer(x)); let q = tidy(t, q); if facts.len() < 70 && !counts(t, &[q]) { facts.push((x, q)) } }
    let g = formula(t, &mut atoms, p);
    let fs: Vec<Fm> = facts.iter().map(|f| formula(t, &mut atoms, f.1)).collect();
    if atoms.len() > 40 { return None }
    let mut sums = Sums::default();
    let mut read = vec![];
    for &a in &atoms { read.push(match parts(t, a) {
        Some((f @ ("LE.le" | "LT.lt" | "Eq"), xs)) if ["Nat", "Int"].iter().any(|n| t.cx.is(xs[0], n)) => { let n = xs.len(); let d = plus(&sums.of(t, xs[n - 1])?, -1, &sums.of(t, xs[n - 2])?); Some((f, d)) }
        _ => None }) }
    let one = Sums::unit(WIDE, 1);
    let clash = |v: &[Option<bool>]| {
        let (mut rows, mut cases) = (sums.always.clone(), vec![]);
        for (r, x) in read.iter().zip(v) { if let (Some((f, d)), Some(x)) = (r, x) { let back = plus(&Sums::unit(0, 0), -1, d); match (*f, x) {
            ("LE.le", true) => rows.push(d.clone()), ("LE.le", false) => rows.push(plus(&back, -1, &one)), ("LT.lt", true) => rows.push(plus(d, -1, &one)), ("LT.lt", false) => rows.push(back),
            (_, true) => rows.extend([d.clone(), back]), _ => cases.push([vec![plus(d, -1, &one)], vec![plus(&back, -1, &one)]]) } } }
        cases.extend(sums.either.iter().cloned());
        Sums::refutes(rows, &cases, &mut 80)
    };
    fn go(g: &Fm, fs: &[&Fm], v: &mut Vec<Option<bool>>, left: &mut u32, clash: &dyn Fn(&[Option<bool>]) -> bool) -> bool {
        let mut wait = match holds(g, v) { Ok(true) => return true, Ok(false) => None, Err(i) => Some(i) };
        for f in fs { match holds(f, v) { Ok(false) => return true, Err(i) => { wait.get_or_insert(i); } _ => {} } }
        let Some(i) = wait else { return clash(v) };
        if *left == 0 { return false }
        *left -= 1;
        let r = [true, false].into_iter().all(|b| { v[i] = Some(b); go(g, fs, v, left, clash) });
        v[i] = None;
        r
    }
    let valid = |on: &[bool]| go(&g, &fs.iter().zip(on).filter(|x| *x.1).map(|x| x.0).collect::<Vec<_>>(), &mut vec![None; atoms.len()], &mut 300, &clash);
    let mut on = vec![true; fs.len()];
    if !valid(&on) { return None }
    for i in (0..on.len()).rev() { on[i] = false; on[i] = !valid(&on) }
    let used: Vec<(E, E)> = facts.iter().zip(&on).filter(|x| *x.1).map(|x| *x.0).collect();
    if used.len() > most { return None }
    let s = t.shape_of(p, Style::Native, false);
    let flat = |t: &mut Tr, q: E| { let mut a = vec![]; let s = t.shape_of(q, Style::Native, false); formula(t, &mut a, q); !branches(t, s) && !matches!(t.cx.n(q), Pi(..)) && a.iter().all(|&x| readable(t, x)) };
    let mut goal = vec![];
    formula(t, &mut goal, p);
    if !forks(t, s) && goal.iter().all(|&x| readable(t, x)) && used.iter().all(|f| flat(t, f.1)) { if let Some(key) = t.site(site, "omega") {
        let r = tactic_call(t, "omega", p, &used, &[], bound, true);
        log(t, "counted");
        return Some((t.mark(key, r), s, p))
    } }
    t.l.dec.arith.opaque = true;
    let r = by_cases(t, site, "omega", p, &used, &[], bound, true);
    t.l.dec.arith.opaque = false;
    r
}

/// p follows from some of the facts by the laws of an order.
fn ordered(t: &mut Tr, site: E, facts: &[(E, E)], eqs: &[E], laws: &[E], p: E) -> Option<(A, Sh, E)> {
    let mut all = facts.to_vec();
    for &x in eqs { let q = t.cx.quiet(|c| c.infer(x)); let q = tidy(t, q); all.push((x, q)) }
    let (n, mut atoms, was) = (all.len(), vec![], std::mem::take(&mut t.l.dec.arith.written));
    let g = formula(t, &mut atoms, p);
    let mut fs: Vec<Fm> = all.iter().map(|f| formula(t, &mut atoms, f.1)).collect();
    let (a, point) = atoms.iter().find_map(|&q| match parts(t, q) { Some(("LE.le" | "LT.lt", xs)) if xs.len() == 4 && !["Nat", "Int", "Fin"].iter().any(|n| t.cx.is(xs[0], n)) => Some((xs[0], xs[2])), _ => None })?;
    // reify reads no points of a record or function type, and no order that the line opens
    let heads = [named("LE.le"), named("LT.lt")];
    if heads.iter().any(|c| t.l.dec.arith.opened.contains(c)) { return None }
    let w = t.cx.openly(20_000, |c| c.whnf(a))?;
    if matches!(t.cx.n(w), Pi(..)) || ["Subtype", "Prod", "Set.Elem", "NNReal", "Nonneg"].iter().any(|n| t.cx.is(w, n) || t.cx.is(a, n)) { return None }
    let mine = atoms.clone();
    for &x in laws { let q = t.cx.quiet(|c| c.infer(x)); fs.push(formula(t, &mut atoms, q)) }
    t.l.dec.arith.written = was;
    if atoms.len() > 90 { return None }
    let valid = |on: &[bool]| entailed(&g, &fs.iter().enumerate().filter(|x| x.0 >= n || on[x.0]).collect::<Vec<_>>(), &mut vec![None; atoms.len()], &mut (400_000 / (fs.len() as u32 + 50)), &mut vec![false; fs.len()]);
    let mut on = vec![true; n];
    if !valid(&on) { return None }
    for i in (0..n).rev() { on[i] = false; on[i] = !valid(&on) }
    let k = known(t, a, &[&mine[..], &[site]].concat());
    let bounded = mentions(t, &mine, |s| s == "Max.max" || s == "Min.min");
    let (name, module, i) = match (k.order, k.lattice, k.sup, k.inf, k.partial, k.pre) {
        (Some(i), ..) => ("in_linear", "Defs.LinearOrder", i), (_, Some(i), ..) if bounded => ("in_lattice", "Defs.Lattice", i), (_, _, Some(i), ..) if bounded => ("in_sup", "Defs.Lattice", i),
        (_, _, _, Some(i), ..) if bounded => ("in_inf", "Defs.Lattice", i), (_, _, _, _, Some(i), _) => ("in_partial", "Defs.PartialOrder", i), (.., Some(i)) => ("in_preorder", "Defs.PartialOrder", i), _ => return None };
    if !after(t, &format!("Mathlib.Order.{module}")) { return None }
    let key = t.site(site, "order")?;
    t.l.dec.arith.read.extend(heads);
    let point = mine.iter().flat_map(|&q| t.cx.spine(q).1).find(|&x| matches!(t.cx.n(x), Local(_, ty, _) if ty == a)).unwrap_or(point);
    let (l, r) = (t.alev(a), [("{α", t.ty(a)), ("⦃cα", t.code(a)), ("⦃o", t.val(i)), ("", t.val(point))]);
    let over = t.at(name, &l, &r);
    let used = all.iter().zip(&on).filter(|x| *x.1).map(|x| *x.0).rev().reduce(|(y, q), (x, p)| (con(t, "TrBase.both", &[p, q, x, y]), con(t, "And", &[p, q])));
    let (g, points, tt) = (t.val(p), t.l.o.global("points", ""), t.l.o.global("tt", "0"));
    let q = t.l.o.raw("creify $g", &[points]);
    let f = match used { Some((x, h)) => { let (c, x) = (t.val(h), t.check(x, h, EL)); t.at("by_order", &l, &[r[0], ("", over), ("{H", c), ("{G", g), ("", x)]) } None => t.at("by_order₀", &l, &[r[0], ("", over), ("{G", g)]) };
    let x = t.l.o.apps(f, &[q, tt]);
    log(t, "order");
    Some((t.mark(key, x), EL, p))
}
