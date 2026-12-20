// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One spelling for terms that differ by unfolding, so that antt reads, types and unfolds less. A field of an open instance or structure becomes what
//! it reduces to, if that is about as small; short abbreviations of types are unfolded; arguments are η-contracted. In the bodies of definitions,
//! matchers and structural recursions are unfolded down to the recursors. No type of a term is inferred, so all this works under binders.
use crate::env::*;
use crate::kernel::*;
use crate::term::N::*;
use crate::term::*;
use crate::util::*;
use std::sync::LazyLock;

fn all(names: &[&str]) -> Vec<Name> { names.iter().filter_map(|s| find(s)).collect() }
/// These give their last argument.
static WRAP: LazyLock<Vec<Name>> = LazyLock::new(|| all(&["inferInstance", "inferInstanceAs"]));
/// The shapes of statements and the rules for proofs read the λs that these take.
static KEEP: LazyLock<Vec<Name>> = LazyLock::new(|| all(&["Exists", "Exists.intro", "Exists.casesOn", "Exists.elim", "Eq.ndrec", "Eq.subst", "congrArg"]));
/// Case analyses under other names.
static SMALL: LazyLock<Vec<Name>> = LazyLock::new(|| all(&["cond", "Bool.and", "Bool.or", "Bool.not", "Bool.and'", "Bool.or'", "Bool.not'"]));
/// The parts of a structural recursion as Lean compiles it.
fn recursion(c: Name) -> bool { [".brecOn", ".brecOn.go", "._f"].iter().any(|s| show(c).ends_with(s)) }
/// What a field holds: a datum or a type, a predicate, or a proof.
#[derive(Clone, Copy, PartialEq)]
enum Holds { Data, Pred, Proof }
#[derive(Default)]
pub struct State { done: Map<E, E>, reduced: Map<E, E>, forced: Map<E, Option<E>>, sizes: Map<E, u32>, holds: Map<(Name, u32), Holds>, opens: Map<E, bool>, abbreviates: Map<Name, Option<usize>> }

impl Cx {
    /// e, the type or the value of c, spelled unless the base has c.
    pub(crate) fn respell(&mut self, c: Name, e: E) -> E {
        if crate::base::all(c).is_empty() { self.spell(e) } else { e }
    }
    /// As respell, for the type e. The conclusion of a written theorem stays as it is if it is an equation or equivalence whose sides would fall together.
    pub(crate) fn respell_type(&mut self, c: Name, e: E) -> E {
        let t = self.respell(c, e);
        if !matches!(decl(c).kind, Kind::Thm(_)) || decl(c).range.is_none() { return t }
        let (mut a, mut b, mut pis) = (e, t, vec![]);
        while let (Pi(_, x), Pi(_, y)) = (self.n(a), self.n(b)) { pis.push(b); (a, b) = (x, y) }
        let xs = self.args(b).1;
        if !(self.is(b, "Eq") && xs.len() == 3 || self.is(b, "Iff") && xs.len() == 2) || !self.one_text(xs[xs.len() - 2], xs[xs.len() - 1], &mut Set::default()) { return t }
        pis.iter().rev().fold(a, |r, &p| { let Pi(d, _) = self.n(p) else { unreachable!() }; self.remk(p, Pi(d, r)) })
    }
    /// The translations of a and b may be one text, which has no redexes, and no parameters for fields and constructors.
    fn one_text(&mut self, a: E, b: E, seen: &mut Set<(E, E)>) -> bool {
        let [a, b] = [a, b].map(|mut e| loop {
            let (h, xs) = self.args(e);
            e = match self.n(h) { Lam(..) if !xs.is_empty() => self.at(h, &xs), Let(_, v, r) => { let r = self.put(r, &[v]); self.at(r, &xs) } _ => break self.contract(e) }
        });
        if a == b || !seen.insert((a, b)) { return true }
        let ((f, xs), (g, ys)) = (self.args(a), self.args(b));
        let (n, m) = match (self.as_field(a), self.as_field(b), self.n(f), self.n(g)) {
            (Some((_, i, x, n)), Some((_, j, y, m)), ..) => { if i != j || !self.one_text(x, y, seen) { return false } (n, m) }
            (_, _, Const(c, _), Const(d, _)) if c == d => { let k = if let Kind::Ctor { params, .. } = decl(c).kind { params } else { 0 }; (xs.len().saturating_sub(k), ys.len().saturating_sub(k)) }
            (_, _, Lam(_, x), Lam(_, y)) => return self.one_text(x, y, seen),
            (_, _, Pi(t, x), Pi(u, y)) => return self.one_text(t, u, seen) && self.one_text(x, y, seen),
            _ if f == g => (xs.len(), ys.len()),
            _ => return false,
        };
        n == m && (1..=n).all(|k| self.one_text(xs[xs.len() - k], ys[ys.len() - k], seen))
    }
    /// The body e of the definition c, with matchers and case analyses on data unfolded down to the recursors.
    pub(crate) fn cases_in_place(&mut self, c: Name, e: E) -> E {
        let d = decl(c);
        if !crate::base::all(c).is_empty() || d.proj.is_some() || d.matcher || d.aux_rec || d.no_confusion || d.instance { return e }
        let Kind::Def(v, _) = d.kind else { return e };
        if !env().names_any(v, |k| env().decls[k as usize].as_ref().is_some_and(|d| d.matcher || d.aux_rec || SMALL.contains(&k) || recursion(k))) || show(c).ends_with(".brecOn.go") || SMALL.contains(&c) { return e }
        if self.names_large(e) { return e }
        self.in_place(e, &mut Map::default())
    }
    /// In e, a function that may compute is applied to a numeral above 3000, or to the name of one. A case analysis must not start that in unary.
    pub(crate) fn names_large(&mut self, e: E) -> bool {
        let (mut todo, mut seen) = (vec![e], Set::default());
        while let Some(e) = todo.pop() {
            if !seen.insert(e) { continue }
            if let (App(_, mut x), false) = (self.n(e), self.head_const(e).is_some_and(|c| ci(c).kind != CK::Def || !show(c).starts_with("Nat.") && !decl(c).open_by_mark())) {
                if let Const(c, _) = self.n(x) { if matches!(decl(c).kind, Kind::Def(v, _) if env().size(v) < 20) && decl(c).levels.is_empty() { x = self.value(x).0 } }
                if let Nat(i) = self.n(x) { if self.nats[i as usize].approx() > 3000.0 { return true } }
            }
            self.n(e).map(|x, _| { todo.push(x); x });
        }
        false
    }
    fn in_place(&mut self, e: E, seen: &mut Map<E, E>) -> E {
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return e }
        if let Some(&r) = seen.get(&e) { return r }
        deep();
        let r = if let App(..) = self.n(e) {
            let (h, mut xs) = self.args(e);
            if matches!(self.n(h), Const(c, _) if ci(c).kind == CK::Thm) { return e }
            for i in 0..xs.len() { xs[i] = self.in_place(xs[i], seen) }
            let h = self.in_place(h, seen);
            let r = self.apps(h, &xs);
            let whole = self.head_const(h).is_some_and(recursion);
            let t = self.case_step(h, &xs).filter(|&t| whole || self.text_size(t) <= self.text_size(r).saturating_mul(2).saturating_add(30));
            t.map(|t| self.in_place(t, seen)).filter(|&t| !whole || self.text_size(t) <= 4000).unwrap_or(r)
        } else { let n = self.n(e).map(|x, _| self.in_place(x, seen)); self.remk(e, n) };
        seen.insert(e, r);
        seen.insert(r, r);
        r
    }
    /// One step of in_place at the head h.
    fn case_step(&mut self, h: E, xs: &[E]) -> Option<E> {
        let Const(c, ls) = self.n(h) else { return None };
        let d = decl(c);
        if !crate::level::no_zeros(self, c, ls) { return None }
        if let Kind::Rec(r) = &d.kind {
            if xs.len() <= r.major() || !self.of_data(r.ind) { return None }
            if !ci(c).eta {
                let (k, zs) = self.args(xs[r.major()]);
                let rule = r.rules.iter().find(|u| self.head_const(k) == Some(u.ctor)).filter(|u| u.fields <= zs.len())?;
                let at = self.ls(ls);
                let rhs = self.import(rule.rhs, &d.levels, &at);
                return Some(self.at(rhs, &[&xs[..r.params + r.motives + r.minors], &zs[zs.len() - rule.fields..], &xs[r.major() + 1..]].concat()));
            }
            if r.motives != 1 || r.minors != 1 { return None }
            let (major, n) = (xs[r.major()], r.rules[0].fields);
            let mut ys: Vec<E> = (0..n as u32).map(|i| self.field_of(major, i).unwrap_or_else(|| self.mk(Proj(r.ind, i, major)))).collect();
            ys.extend(&xs[r.major() + 1..]);
            return Some(self.at(xs[r.params + r.motives], &ys));
        }
        let cases = d.aux_rec && (show(c).ends_with(".casesOn") || show(c).ends_with(".recOn"));
        if recursion(c) && matches!(d.kind, Kind::Def(..)) {
            if let Some(t) = show(c).strip_suffix(".brecOn").or(show(c).strip_suffix(".brecOn.go")) {
                let t = find(t).filter(|&t| ci(t).kind == CK::Ind)?;
                if ind(t).indices > 0 || ind(t).all.len() > 1 || !self.of_data(t) || find(&format!("{}.rec_1", show(t))).is_some() || xs.len() < ind(t).params + 3 { return None }
            } else if !xs.iter().any(|&x| self.is_ctor_app(x)) { return None }
            let v = self.value(h).0;
            return Some(self.at(v, xs));
        }
        if !(d.matcher || cases || SMALL.contains(&c)) || !matches!(d.kind, Kind::Def(..)) || !crate::base::all(c).is_empty() { return None }
        if cases { let t = find(show(c).rsplit_once('.')?.0)?; if !self.of_data(t) || ind(t).indices > 0 { return None } }
        let v = self.value(h).0;
        let (mut b, mut n) = (v, 0);
        while let Lam(_, r) = self.n(b) { b = r; n += 1 }
        (xs.len() >= n).then(|| self.at(v, xs))
    }
    fn spell(&mut self, e: E) -> E {
        if let Const(..) = self.n(e) { return self.expand(e) }
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return e }
        if let Some(&r) = self.k.spell.done.get(&e) { return r }
        deep();
        let r = match self.n(e) {
            App(..) => {
                let (h, mut xs) = self.args(e);
                for i in 0..xs.len() { xs[i] = self.spell(xs[i]) }
                if !self.head_const(h).is_some_and(|c| ci(c).kind == CK::Rec || KEEP.contains(&c)) { for i in 0..xs.len() { if let Lam(..) = self.n(xs[i]) { xs[i] = self.contract(xs[i]) } } }
                let h = match self.n(h) { Proj(s, i, x) => { let x = self.spell(x); self.mk(Proj(s, i, x)) } Const(..) => h, _ => self.spell(h) };
                let r = self.apps(h, &xs);
                self.reduce(r)
            }
            Let(a, v, b) if self.head_const(a).is_some_and(|c| decl(c).class && self.of_data(c)) => {
                let (v, b) = (self.spell(v), self.spell(b));
                self.put(b, &[v])
            }
            n => { let n = n.map(|x, _| self.spell(x)); let r = self.remk(e, n); self.reduce(r) }
        };
        self.k.spell.done.insert(e, r);
        r
    }
    /// c is a field that holds a predicate.
    pub(crate) fn is_prop_head(&mut self, c: Name) -> bool {
        let Some(p) = decl(c).proj else { return false };
        let Kind::Ctor { ind, .. } = decl(p.ctor).kind else { unreachable!() };
        self.holds(ind, p.index as u32) == Holds::Pred
    }
    /// The elements of the type `family` are data.
    fn of_data(&mut self, family: Name) -> bool {
        let own = self.own_params(family);
        let mut arity = self.const_type(family, own);
        loop { match self.n(arity) { Pi(_, rest) => arity = rest, Sort(l) => return self.never_zero(l), _ => return false } }
    }
    /// As inst, on terms that are spelled: what the substitution makes reducible is reduced.
    pub fn inst_spelled(&mut self, e: E, xs: &[E]) -> E { if xs.iter().all(|&x| matches!(self.n(x), Local(..))) { self.inst(e, xs) } else { self.put(e, xs) } }
    fn put(&mut self, e: E, xs: &[E]) -> E {
        if xs.is_empty() || self.loose(e) == 0 { return e }
        let mut m = self.memo();
        let r = self.put_at(e, xs, 0, &mut m);
        self.k.memos.push(m);
        r
    }
    fn put_at(&mut self, e: E, xs: &[E], d: u32, m: &mut Memo) -> E {
        if self.loose(e) <= d { return e }
        let key = (e as u64) << 32 | d as u64;
        if let Some(r) = m.get(key) { return r }
        deep();
        let r = match self.n(e) {
            Var(k) => { let n = xs.len() as u32; if k - d >= n { self.mk(Var(k - n)) } else { self.shift(xs[(n - 1 - (k - d)) as usize], d) } }
            App(..) => {
                let (h, mut ys) = self.args(e);
                for i in 0..ys.len() { ys[i] = self.put_at(ys[i], xs, d, m) }
                match self.n(h) {
                    Proj(s, i, x) => { let x = self.put_at(x, xs, d, m); let h = self.mk(Proj(s, i, x)); let r = self.apps(h, &ys); self.reduce(r) }
                    Var(_) => { let g = self.put_at(h, xs, d, m); self.at(g, &ys) }
                    _ => { let g = self.put_at(h, xs, d, m); let r = self.apps(g, &ys); self.reduce(r) }
                }
            }
            n => { let n = n.map(|x, k| self.put_at(x, xs, d + k, m)); let r = self.remk(e, n); self.reduce(r) }
        };
        m.set(key, r);
        r
    }
    pub fn at(&mut self, f: E, xs: &[E]) -> E {
        let (mut b, mut k) = (f, 0);
        while let (Lam(_, r), true) = (self.n(b), k < xs.len()) { b = r; k += 1 }
        if k == 0 { let r = self.apps(f, xs); return if xs.is_empty() { r } else { self.reduce(r) } }
        let g = self.put(b, &xs[..k]);
        self.at(g, &xs[k..])
    }
    /// If e is a field at arguments: the structure's name, the field's number, the term and the number of arguments that follow.
    fn as_field(&self, e: E) -> Option<(Name, u32, E, usize)> {
        let (h, n) = self.head_n(e);
        match self.n(h) {
            Proj(s, i, x) => Some((s, i, x, n)),
            Const(c, _) => {
                let p = decl(c).proj.filter(|p| n > p.params)?;
                let Kind::Ctor { ind, .. } = decl(p.ctor).kind else { unreachable!() };
                let mut f = e;
                for _ in 0..n - p.params - 1 { let App(g, _) = self.n(f) else { unreachable!() }; f = g }
                let App(_, x) = self.n(f) else { unreachable!() };
                Some((ind, p.index as u32, x, n - p.params - 1))
            }
            _ => None,
        }
    }
    fn holds(&mut self, s: Name, i: u32) -> Holds {
        if let Some(&r) = self.k.spell.holds.get(&(s, i)) { return r }
        let r = if !ci(s).eta || !self.data_field(s, i) { Holds::Proof } else {
            let ls = self.own_params(s);
            let t = self.const_type(ind(s).ctors[0], ls);
            let xs = self.open_pis(t, 1, ind(s).params + i as usize + 1).0;
            let mut u = self.local_type(*xs.last().unwrap());
            loop {
                u = self.quiet(|c| c.in_mode(0, |c| c.whnf(u)));
                match self.n(u) {
                    Pi(a, b) => { let y = self.local(self.level(u) + 1, a, 0); u = self.kinst(b, &[y]) }
                    Sort(l) => break if self.never_zero(l) { Holds::Data } else { Holds::Pred },
                    _ => break Holds::Data,
                }
            }
        };
        self.k.spell.holds.insert((s, i), r);
        r
    }
    /// The head h may be unfolded in place.
    fn opens(&mut self, h: E) -> bool {
        if let Some(&r) = self.k.spell.opens.get(&h) { return r }
        let Const(c, ls) = self.n(h) else { unreachable!() };
        let d = decl(c);
        let r = matches!(d.kind, Kind::Def(..)) && (d.open_by_mark() && !d.matcher && !d.aux_rec && !d.no_confusion || show(c) == "id") && ci(c).op == Op::None
            && crate::base::all(c).is_empty() && !env().twinned.contains_key(&c) && crate::level::no_zeros(self, c, ls);
        self.k.spell.opens.insert(h, r);
        r
    }
    /// x as a constructor's application, by unfolding open definitions.
    fn force(&mut self, x: E) -> Option<E> {
        let h = self.head(x);
        match self.n(h) {
            Const(c, _) if ci(c).kind == CK::Ctor => return Some(x),
            Const(..) | Proj(..) | Lam(..) | Let(..) => {}
            _ => return None,
        }
        if let Some(&r) = self.k.spell.forced.get(&x) { return r }
        deep();
        let r = self.force_new(x, h);
        self.k.spell.forced.insert(x, r);
        r
    }
    fn force_new(&mut self, x: E, h: E) -> Option<E> {
        let xs = self.args(x).1;
        if let Some((_, i, y, n)) = self.as_field(x) {
            let w = self.force(y)?;
            let f = self.field_of(w, i)?;
            let t = self.at(f, &xs[xs.len() - n..]);
            return self.force(t);
        }
        let t = match self.n(h) {
            Const(..) if self.opens(h) => { let v = self.value(h).0; self.at(v, &xs) }
            Lam(..) if !xs.is_empty() => self.at(h, &xs),
            Let(_, v, b) => { let b = self.put(b, &[v]); self.at(b, &xs) }
            _ => return None,
        };
        self.force(t)
    }
    /// About the size of the translation, with nothing shared.
    fn text_size(&mut self, e: E) -> u32 {
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return 1 }
        if let Some(&r) = self.k.spell.sizes.get(&e) { return r }
        let mut r = 1u32;
        if let Some((_, _, x, n)) = self.as_field(e) {
            let xs = self.args(e).1;
            r = r.saturating_add(self.text_size(x));
            for &y in &xs[xs.len() - n..] { r = r.saturating_add(self.text_size(y)) }
        } else if let Lam(_, b) = self.n(e) { r = r.saturating_add(self.text_size(b)) } else if let App(..) = self.n(e) {
            let (h, xs) = self.args(e);
            r = self.text_size(h);
            for &y in xs.iter() { r = r.saturating_add(self.text_size(y)) }
        } else { self.n(e).map(|x, _| { r = r.saturating_add(self.text_size(x)); x }); }
        self.k.spell.sizes.insert(e, r);
        r
    }
    /// e with η contracted, for functions and for structures.
    fn contract(&mut self, e: E) -> E {
        if let Lam(a, b) = self.n(e) {
            let b2 = self.contract(b);
            if let App(f, x) = self.n(b2) { if self.n(x) == Var(0) && !self.names_index(f, 0) { let z = self.mk(Var(0)); return self.inst(f, &[z]) } }
            return if b2 == b { e } else { self.remk(e, Lam(a, b2)) };
        }
        let (h, xs) = self.args(e);
        let Const(c, _) = self.n(h) else { return e };
        let Kind::Ctor { ind, params, fields } = decl(c).kind else { return e };
        if xs.len() != params + fields || !decl(ind).class || !matches!(self.n(h), Const(_, ls) if crate::level::no_zeros(self, c, ls)) { return e }
        let mut of = None;
        for i in 0..fields {
            if self.holds(ind, i as u32) == Holds::Proof { continue }
            let x = self.contract(xs[params + i]);
            match self.as_field(x) { Some((s, j, y, 0)) if s == ind && j as usize == i && of.is_none_or(|o| o == y) => of = Some(y), _ => return e }
            // The parameters must be those of the term's type. A bare projection doesn't show them, so the field's type must.
            if let Proj(..) = self.n(x) {
                let ls = self.own_params(ind);
                let mut t = self.const_type(c, ls);
                for k in 0..params + i { let Pi(a, b) = self.n(t) else { unreachable!() }; if k < params && !matches!(self.n(a), Sort(l) if self.never_zero(l)) { return e } t = b }
                let Pi(a, _) = self.n(t) else { unreachable!() };
                if !(0..params).all(|k| self.names_index(a, (i + k) as u32)) { return e }
            } else if self.args(x).1[..params] != xs[..params] { return e }
        }
        of.unwrap_or(e)
    }
    /// Whether `index` is loose in `term`.
    fn names_index(&self, term: E, index: u32) -> bool {
        fn go(c: &Cx, t: E, i: u32, seen: &mut Set<(E, u32)>) -> bool {
            // The highest loose index of t is loose(t) - 1, so only a term with a higher one than i has to be searched.
            if c.loose(t) <= i + 1 { return c.loose(t) > i }
            let mut found = false;
            if seen.insert((t, i)) { c.n(t).map(|x, d| { found = found || go(c, x, i + d, seen); x }); }
            found
        }
        go(self, term, index, &mut Set::default())
    }
    /// e is a variable or a chain of fields of one, perhaps applied.
    fn on_variable(&self, mut e: E) -> bool {
        while let Some((_, _, x, _)) = self.as_field(e) { e = x }
        matches!(self.n(self.head(e)), Var(_) | Local(..))
    }
    /// The spelling of e, whose parts are spelled already.
    pub(crate) fn reduce(&mut self, e: E) -> E {
        if let (App(f, x), Const(c, _)) = (self.n(e), self.n(self.head(e))) { if WRAP.contains(&c) && self.head_n(f).1 == 1 { return x } }
        let Some((s, i, x, n)) = self.as_field(e) else { return self.expand(e) };
        if matches!(self.n(self.head(x)), Var(_) | Local(..)) { return e }
        if let Some(&r) = self.k.spell.reduced.get(&e) { return r }
        let r = self.reduce_new(e, s, i, x, n).unwrap_or(e);
        self.k.spell.reduced.insert(e, r);
        r
    }
    /// The number of arguments at which c is an abbreviation of a type.
    fn abbreviates(&mut self, c: Name) -> Option<usize> {
        if let Some(&r) = self.k.spell.abbreviates.get(&c) { return r }
        let d = decl(c);
        let r = if !matches!(d.kind, Kind::Def(..)) || !d.open_by_mark() || d.proj.is_some() || d.matcher || d.aux_rec || d.no_confusion || !crate::base::all(c).is_empty() || env().twinned.contains_key(&c) { None } else {
            let ls = self.own_params(c);
            let (mut t, mut n) = (self.const_type(c, ls), 0);
            while let Pi(_, b) = self.n(t) { t = b; n += 1 }
            matches!(self.n(t), Sort(l) if self.never_zero(l)).then_some(n)
        };
        self.k.spell.abbreviates.insert(c, r);
        r
    }
    /// e, unfolded if it is a short abbreviation of a type.
    fn expand(&mut self, e: E) -> E {
        let (h, n) = self.head_n(e);
        let Const(c, ls) = self.n(h) else { return e };
        if self.abbreviates(c) != Some(n) { return e }
        if let Some(&r) = self.k.spell.reduced.get(&e) { return r }
        let mut r = e;
        if crate::level::no_zeros(self, c, ls) {
            let (v, xs) = (self.value(h).0, self.args(e).1);
            let mut b = v;
            while let Lam(_, x) = self.n(b) { b = x }
            if self.text_size(b) <= 40 {
                let t = self.at(v, &xs);
                let good = match self.n(self.head(t)) { Const(d, _) => !matches!(ci(d).kind, CK::Rec | CK::Quot) && !decl(d).matcher && !decl(d).aux_rec, Proj(..) | Var(_) | Local(..) => true, _ => false };
                if good && self.text_size(t) <= self.text_size(e).saturating_mul(2).saturating_add(4) { r = t }
            }
        }
        self.k.spell.reduced.insert(e, r);
        r
    }
    /// Field i of x : s at n arguments. An implementation (a λ, a record, a case analysis) is taken only from a constructor's application.
    fn reduce_new(&mut self, e: E, s: Name, i: u32, x: E, n: usize) -> Option<E> {
        if self.holds(s, i) != Holds::Data { return None }
        let w = self.force(x)?;
        let Const(c, ls) = self.n(self.head(w)) else { unreachable!() };
        if !crate::level::no_zeros(self, c, ls) { return None }
        let f = self.field_of(w, i)?;
        let xs = self.args(e).1;
        let r = self.at(f, &xs[xs.len() - n..]);
        let r = self.contract(r);
        if self.is_ctor_app(x) && self.text_size(r) <= self.text_size(e) { return Some(r) }
        match self.n(self.head(r)) {
            Lam(..) | Let(..) | Pi(..) => return None,
            Const(c, _) if ci(c).kind == CK::Ctor && ci(c).eta && self.head_n(r).1 > 0 || ci(c).kind == CK::Rec || decl(c).matcher || decl(c).aux_rec => return None,
            _ => {}
        }
        let (a, b) = (self.text_size(e), self.text_size(r));
        (b <= a || self.on_variable(r) && b <= a + 6).then_some(r)
    }
}
