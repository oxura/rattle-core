// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

//! Lean's terms and levels, hash-consed in one arena for each thread. Bound variables are indices.
//! A local is its level (above all levels in its scope), its type and a tag, so caches hold across scopes.
use crate::big::Big;
use crate::env::*;
use crate::kernel::Memo;
use crate::util::*;

pub type E = u32;
pub type L = u32;
/// An interned list of levels.
pub type Ls = u32;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LN { Zero, Succ(L), Max(L, L), IMax(L, L), Param(Name) }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum N {
    Var(u32),
    /// level, type, tag (the translator's; the kernel ignores it)
    Local(u32, E, u32),
    /// level, type, and an index into Cx::lets for (value, tag)
    LetLocal(u32, E, u32),
    Sort(L),
    Const(Name, Ls),
    App(E, E),
    Lam(E, E),
    Pi(E, E),
    Let(E, E, E),
    Proj(Name, u32, E),
    Nat(u32),
    Str(u32),
}
use N::*;

#[derive(Clone, Copy)]
pub struct Node {
    pub n: N, pub loose: u32, pub level: u32,
    /// The first node whose newest part is this one, or 0. Such a node is not in the table.
    up: E,
}

#[derive(Default)]
pub struct Cx {
    pub nodes: Vec<Node>,
    /// Open addressing; a slot has a hash in its high half and a node's number + 1 in the low.
    table: Vec<u64>,
    filled: usize,
    pub lnodes: Vec<LN>,
    ltable: Map<LN, L>,
    pub lss: Vec<Vec<L>>,
    lstable: Map<Vec<L>, Ls>,
    pub nats: Vec<Big>,
    nattable: Map<Big, u32>,
    pub strs: Vec<String>,
    strtable: Map<String, u32>,
    pub lets: Vec<(E, u32)>,
    lettable: Map<(E, u32), u32>,
    /// The name and kind of a Lam, Pi or Let, as first seen.
    pub binder: Map<E, (Name, Bi)>,
    /// The names that the item at hand gives its binders, and whether import records them.
    pub named: Map<E, Name>,
    pub naming: bool,
    /// dec_elim: whether a bound variable stands in a term, and the term without it
    pub has: std::cell::RefCell<Map<(E, u32), bool>>,
    pub lowered: Map<(E, u32), E>,
    pub k: crate::kernel::Caches,
    /// It serves what all threads share.
    pub side: bool,
}

impl N {
    #[inline]
    pub fn map(self, mut visit: impl FnMut(E, u32) -> E) -> N {
        match self {
            App(fun, arg) => App(visit(fun, 0), visit(arg, 0)),
            Lam(ty, body) => Lam(visit(ty, 0), visit(body, 1)),
            Pi(ty, body) => Pi(visit(ty, 0), visit(body, 1)),
            Let(ty, val, body) => Let(visit(ty, 0), visit(val, 0), visit(body, 1)),
            Proj(of, field, whole) => Proj(of, field, visit(whole, 0)),
            Var(_) | Local(..) | LetLocal(..) | Sort(_) | Const(..) | Nat(_) | Str(_) => self,
        }
    }
}

impl Cx {
    #[inline] pub fn n(&self, e: E) -> N { crate::util::deep(); self.nodes[e as usize].n }
    #[inline] pub fn loose(&self, e: E) -> u32 { self.nodes[e as usize].loose }
    /// The highest level of a local in e, 0 if none.
    #[inline] pub fn level(&self, e: E) -> u32 { self.nodes[e as usize].level }
    #[inline]
    pub fn mk(&mut self, n: N) -> E {
        let newest = match n {
            App(a, b) | Lam(a, b) | Pi(a, b) => a.max(b),
            Let(a, b, c) => a.max(b).max(c),
            Proj(_, _, a) => a,
            _ => return self.intern(n),
        };
        let up = self.nodes[newest as usize].up;
        if up == 0 {
            let e = self.fresh(n);
            self.nodes[newest as usize].up = e;
            return e;
        }
        if self.nodes[up as usize].n == n { up } else { self.intern(n) }
    }
    fn intern(&mut self, n: N) -> E {
        if self.filled * 2 >= self.table.len() {
            let mut t = vec![0u64; (self.table.len() * 2).max(1024)];
            let mask = t.len() - 1;
            for &s in self.table.iter().filter(|&&s| s != 0) {
                let mut i = (s >> 32) as usize & mask;
                while t[i] != 0 { i = (i + 1) & mask }
                t[i] = s;
            }
            self.table = t;
        }
        let (tag, a, b, c) = match n {
            Var(a) => (0, a, 0, 0), Local(a, b, c) => (1, a, b, c), LetLocal(a, b, c) => (2, a, b, c), Sort(a) => (3, a, 0, 0),
            Const(a, b) => (4, a, b, 0), App(a, b) => (5, a, b, 0), Lam(a, b) => (6, a, b, 0), Pi(a, b) => (7, a, b, 0),
            Let(a, b, c) => (8, a, b, c), Proj(a, b, c) => (9, a, b, c), Nat(a) => (10, a, 0, 0), Str(a) => (11, a, 0, 0),
        };
        let x = ((a as u64) << 32 | b as u64) ^ ((c as u64) << 4 | tag).wrapping_mul(0x9e3779b97f4a7c15);
        let x = x as u128 * 0xf1357aea2e62a9c5;
        let h = ((x >> 64) as u64 ^ x as u64) >> 32;
        let mask = self.table.len() - 1;
        let mut i = h as usize & mask;
        while self.table[i] != 0 {
            let s = self.table[i];
            if s >> 32 == h && self.nodes[(s as u32 - 1) as usize].n == n { return s as u32 - 1 }
            i = (i + 1) & mask;
        }
        let e = self.fresh(n);
        self.table[i] = h << 32 | (e + 1) as u64;
        self.filled += 1;
        e
    }
    #[inline]
    fn fresh(&mut self, n: N) -> E {
        let (mut loose, mut level) = match n { Var(k) => (k + 1, 0), Local(l, ..) | LetLocal(l, ..) => (0, l), _ => (0, 0) };
        n.map(|x, k| {
            let part = &self.nodes[x as usize];
            loose = loose.max(part.loose.saturating_sub(k));
            level = level.max(part.level);
            x
        });
        let e = self.nodes.len();
        if e >= 400_000_000 { crate::fail!("too-large", "{e} nodes") }
        self.nodes.push(Node { n, loose, level, up: 0 });
        e as E
    }
    /// A node made from old, which keeps old's binder name.
    pub fn remk(&mut self, old: E, n: N) -> E {
        let e = self.mk(n);
        if e != old && matches!(n, Lam(..) | Pi(..) | Let(..)) {
            if let Some(&b) = self.binder.get(&old) { self.binder.entry(e).or_insert(b); }
            if !self.named.is_empty() { if let Some(&b) = self.named.get(&old) { self.named.entry(e).or_insert(b); } }
        }
        e
    }
    pub fn local(&mut self, level: u32, ty: E, tag: u32) -> E { self.mk(Local(level, ty, tag)) }
    pub fn let_local(&mut self, level: u32, ty: E, val: E, tag: u32) -> E {
        let n = self.lets.len() as u32;
        let i = *self.lettable.entry((val, tag)).or_insert(n);
        if i == n { self.lets.push((val, tag)) }
        self.mk(LetLocal(level, ty, i))
    }
    pub fn binder_name(&self, b: E) -> Option<Name> { self.named.get(&b).copied().or_else(|| self.binder.get(&b).map(|x| x.0)) }
    /// The bits from 20 on hold a hash of the binder's name.
    pub fn tag(&self, x: E) -> u32 { match self.n(x) { Local(_, _, t) => t & 0xfffff, LetLocal(_, _, i) => self.lets[i as usize].1, _ => unreachable!() } }
    #[inline] pub fn local_type(&self, x: E) -> E { match self.n(x) { Local(_, t, _) | LetLocal(_, t, _) => t, _ => unreachable!() } }
    #[inline] pub fn app(&mut self, f: E, x: E) -> E { self.mk(App(f, x)) }
    #[inline] pub fn apps(&mut self, mut fun: E, args: &[E]) -> E { for &a in args { fun = self.app(fun, a) } fun }
    pub fn konst(&mut self, c: Name, ls: &[L]) -> E { let ls = self.levels(ls); self.mk(Const(c, ls)) }
    pub fn call(&mut self, global: &str, levels: &[L], args: &[E]) -> E { let fun = self.konst(named(global), levels); self.apps(fun, args) }
    #[inline] pub fn head(&self, mut term: E) -> E { loop { match self.n(term) { App(fun, _) => term = fun, _ => return term } } }
    #[inline] pub fn head_const(&self, term: E) -> Option<Name> { let Const(c, _) = self.n(self.head(term)) else { return None }; Some(c) }
    pub fn is(&self, e: E, name: &str) -> bool { self.head_const(e).is_some_and(|c| show(c) == name) }
    pub fn spine(&self, mut term: E) -> (E, Vec<E>) {
        let (top, count) = self.head_n(term);
        let mut args = vec![0; count];
        for slot in args.iter_mut().rev() { let App(fun, arg) = self.n(term) else { unreachable!() }; (*slot, term) = (arg, fun) }
        (top, args)
    }
    pub fn nat(&mut self, n: Big) -> E {
        let k = self.nats.len() as u32;
        let i = *self.nattable.entry(n.clone()).or_insert(k);
        if i == k { self.nats.push(n) }
        self.mk(Nat(i))
    }
    pub fn string(&mut self, s: &str) -> E {
        let k = self.strs.len() as u32;
        let i = *self.strtable.entry(s.into()).or_insert(k);
        if i == k { self.strs.push(s.into()) }
        self.mk(Str(i))
    }
    #[inline] pub fn above(&self, es: &[E]) -> u32 { es.iter().fold(0, |l, &e| l.max(self.level(e))) + 1 }

    /// f on e's parts, each with its depth, once for each (e, depth).
    #[inline]
    fn walk(&mut self, e: E, d: u32, m: &mut Memo, mut f: impl FnMut(&mut Cx, E, u32, &mut Memo) -> E) -> E {
        let key = (e as u64) << 32 | d as u64;
        if let Some(r) = m.get(key) { return r }
        let n = self.n(e).map(|x, k| f(self, x, d + k, m));
        let r = self.remk(e, n);
        m.set(key, r);
        r
    }
    #[inline]
    fn with_memo(&mut self, f: impl FnOnce(&mut Cx, &mut Memo) -> E) -> E { let mut m = self.memo(); let r = f(self, &mut m); self.k.memos.push(m); r }
    /// The value v of c. If Lean marks c reducible or an instance, the functions of env::FIELDS become projections, but in binder types of λ and in arguments of theorems. So two ways to an instance convert while these functions are shut.
    pub fn read_direct(&mut self, c: Name, v: E) -> E {
        fn go(c: &mut Cx, e: E, m: &mut Memo) -> E {
            if let Lam(a, b) = c.n(e) { let b = go(c, b, m); return c.remk(e, Lam(a, b)) }
            let (h, xs) = c.spine(e);
            let Const(k, _) = c.n(h) else { return c.walk(e, 0, m, |c, x, _, m| go(c, x, m)) };
            if let Kind::Thm(_) = decl(k).kind { return e }
            let Some(&(class, p)) = env().direct.get(&k).filter(|x| xs.len() > x.1.params) else { return c.walk(e, 0, m, |c, x, _, m| go(c, x, m)) };
            let ys: Vec<E> = xs[p.params..].iter().map(|&x| go(c, x, m)).collect();
            let f = c.mk(Proj(class, p.index as u32, ys[0]));
            c.apps(f, &ys[1..])
        }
        let d = decl(c);
        let Kind::Def(raw, _) = d.kind else { return v };
        if !marked(d) || d.range.is_none() || d.matcher || d.aux_rec || d.no_confusion || !env().constants(raw).iter().any(|k| env().direct.contains_key(k)) { return v }
        self.with_memo(|c, m| go(c, v, m))
    }
    /// e with its loose indices raised by n.
    pub fn shift(&mut self, e: E, n: u32) -> E {
        fn go(c: &mut Cx, e: E, n: u32, d: u32, m: &mut Memo) -> E {
            if c.loose(e) <= d { return e }
            if let Var(k) = c.n(e) { return c.mk(Var(k + n)) }
            c.walk(e, d, m, |c, x, d, m| go(c, x, n, d, m))
        }
        if n == 0 || self.loose(e) == 0 { return e }
        self.with_memo(|c, m| go(c, e, n, 0, m))
    }
    /// The last of xs stands for the innermost variable, and the indices past xs drop. If xs are closed, an application whose head
    /// is a variable that becomes a λ is β-reduced. If one is open, xs are shifted under binders and nothing is reduced.
    pub fn inst(&mut self, e: E, xs: &[E]) -> E {
        fn go(c: &mut Cx, e: E, xs: &[E], d: u32, m: &mut Memo) -> E {
            if c.loose(e) <= d { return e }
            let Var(k) = c.n(e) else { return c.walk(e, d, m, |c, x, d, m| go(c, x, xs, d, m)) };
            let n = xs.len() as u32;
            if k - d >= n { return c.mk(Var(k - n)) }
            let key = (e as u64) << 32 | d as u64;
            if let Some(r) = m.get(key) { return r }
            let r = c.shift(xs[(n - 1 - (k - d)) as usize], d);
            m.set(key, r);
            r
        }
        if self.loose(e) == 0 { return e }
        if xs.iter().all(|&x| self.loose(x) == 0) { return self.kinst(e, xs) }
        self.with_memo(|c, m| go(c, e, xs, 0, m))
    }
    /// f at xs, with the λs at its head contracted.
    pub fn beta(&mut self, mut f: E, mut xs: &[E]) -> E {
        while !xs.is_empty() {
            let (mut body, mut k) = (f, 0);
            while k < xs.len() { let Lam(_, b) = self.n(body) else { break }; body = b; k += 1 }
            if k == 0 { break }
            f = self.inst(body, &xs[..k]);
            xs = &xs[k..];
        }
        self.apps(f, xs)
    }
    pub fn head_beta(&mut self, e: E) -> E {
        let (h, n) = self.head_n(e);
        if n == 0 || !matches!(self.n(h), Lam(..)) { return e }
        let (_, xs) = self.args(e);
        self.beta(h, &xs)
    }
    /// `term` with `locals` (of rising levels, any gaps) as bound variables, the last innermost.
    pub fn abstr(&mut self, term: E, locals: &[E]) -> E {
        fn go(c: &mut Cx, t: E, locals: &[E], low: u32, d: u32, m: &mut Memo) -> E {
            if c.level(t) < low { return t }
            if !matches!(c.n(t), Local(..) | LetLocal(..)) { return c.walk(t, d, m, |c, x, d, m| go(c, x, locals, low, d, m)) }
            match locals.iter().rev().position(|&x| x == t) { Some(back) => c.mk(Var(d + back as u32)), None => t }
        }
        let Some(low) = locals.first().map(|&x| self.level(x)).filter(|&low| low <= self.level(term)) else { return term };
        self.with_memo(|c, m| go(c, term, locals, low, 0, m))
    }
    /// Binds the locals by Lam or Pi.
    pub fn bind(&mut self, binder: fn(E, E) -> N, mut locals: &[E], inner: E) -> E {
        let mut closed = self.abstr(inner, locals);
        while let Some((&last, outer)) = locals.split_last() {
            let ty = self.abstr(self.local_type(last), outer);
            (closed, locals) = (self.mk(binder(ty, closed)), outer);
        }
        closed
    }
    /// `term` with `values` for `locals`. No other local in it may have a type that names one of these.
    pub fn subst(&mut self, term: E, locals: &[E], values: &[E]) -> E { let closed = self.abstr(term, locals); self.inst(closed, values) }
    /// Opens up to `most` written Π, with locals from level `first` on and tag 0.
    pub fn open_pis(&mut self, mut ty: E, first: u32, most: usize) -> (Vec<E>, E) {
        let mut locals = vec![];
        while locals.len() < most {
            let Pi(dom, rest) = self.n(ty) else { break };
            let dom = self.inst(dom, &locals);
            locals.push(self.local(first + locals.len() as u32, dom, 0));
            ty = rest;
        }
        ty = self.inst(ty, &locals);
        (locals, ty)
    }

    // Levels
    pub fn lmk(&mut self, n: LN) -> L {
        let k = self.lnodes.len() as L;
        let l = *self.ltable.entry(n).or_insert(k);
        if l == k { self.lnodes.push(n) }
        l
    }
    #[inline] pub fn ln(&self, l: L) -> LN { self.lnodes[l as usize] }
    pub fn lzero(&mut self) -> L { self.lmk(LN::Zero) }
    pub fn lsucc(&mut self, l: L) -> L { self.lmk(LN::Succ(l)) }
    pub fn levels(&mut self, ls: &[L]) -> Ls {
        if let Some(&k) = self.lstable.get(ls) { return k }
        let k = self.lss.len() as Ls;
        self.lss.push(ls.to_vec());
        self.lstable.insert(ls.to_vec(), k);
        k
    }
    pub fn ls(&self, ls: Ls) -> Vec<L> { self.lss[ls as usize].clone() }
    /// Zero for all values of the parameters.
    pub fn is_zero(&self, l: L) -> bool {
        match self.ln(l) {
            LN::Zero => true,
            LN::Succ(_) | LN::Param(_) => false,
            LN::Max(a, b) => self.is_zero(a) && self.is_zero(b),
            LN::IMax(_, b) => self.is_zero(b),
        }
    }
    /// Zero for no value of the parameters.
    pub fn never_zero(&self, l: L) -> bool {
        match self.ln(l) {
            LN::Zero | LN::Param(_) => false,
            LN::Succ(_) => true,
            LN::Max(a, b) => self.never_zero(a) || self.never_zero(b),
            LN::IMax(_, b) => self.never_zero(b),
        }
    }
    pub fn show_level(&self, l: L) -> String {
        match self.ln(l) {
            LN::Zero => "0".into(),
            LN::Succ(a) => format!("{}+1", self.show_level(a)),
            LN::Max(a, b) => format!("max({},{})", self.show_level(a), self.show_level(b)),
            LN::IMax(a, b) => format!("imax({},{})", self.show_level(a), self.show_level(b)),
            LN::Param(n) => show(n).into(),
        }
    }
    /// For messages; what lies deeper than `limit` is "…".
    pub fn show(&self, term: E, limit: u32) -> String {
        use std::fmt::Write;
        fn go(c: &Cx, t: E, left: u32, s: &mut String) {
            let binder = |s: &mut String, parts: &[(&str, E)]| { for &(before, x) in parts { s.push_str(before); go(c, x, left - 1, s) } s.push(')') };
            match c.n(t) {
                Var(k) => write!(s, "#{k}").unwrap(),
                Local(l, ..) | LetLocal(l, ..) => write!(s, "x{l}").unwrap(),
                Sort(l) => write!(s, "Sort({})", c.show_level(l)).unwrap(),
                Const(k, ls) => {
                    s.push_str(show(k));
                    let ls = &c.lss[ls as usize];
                    for (i, &l) in ls.iter().enumerate() { s.push_str(if i == 0 { ".{" } else { "," }); s.push_str(&c.show_level(l)) }
                    if !ls.is_empty() { s.push('}') }
                }
                Nat(i) => s.push_str(&c.nats[i as usize].to_string()),
                Str(i) => write!(s, "{:?}", c.strs[i as usize]).unwrap(),
                _ if left == 0 => s.push('…'),
                App(..) => {
                    let (top, args) = c.spine(t);
                    s.push('(');
                    go(c, top, left - 1, s);
                    for x in args { s.push(' '); go(c, x, left - 1, s) }
                    s.push(')')
                }
                Lam(ty, body) => binder(s, &[("(λ ", ty), (", ", body)]),
                Pi(ty, body) => binder(s, &[("(Π ", ty), (", ", body)]),
                Let(ty, val, body) => binder(s, &[("(let ", ty), (" := ", val), ("; ", body)]),
                Proj(_, field, whole) => { go(c, whole, left - 1, s); write!(s, ".{}", field + 1).unwrap() }
            }
        }
        let mut text = String::new();
        go(self, term, limit, &mut text);
        text
    }
}
