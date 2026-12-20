// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! AnTT's terms and declarations, as the translation builds them and print.rs writes them out.
//! Each translated item has one arena of terms (Out), in which equal terms are one node. Variables are named.
use crate::big::Big;
use crate::util::*;

/// A term: the index of its node in Out.
pub type A = u32;
/// An interned string.
pub type Sym = u32;
/// A variable. Two binders with one V bind the same thing at the same type, so terms over it can be shared.
pub type V = u32;
/// An interned list of terms or of strings.
pub type List = u32;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Mode { Explicit, Implicit, Inst }

/// A node. "Checked only" says that antt can't infer the term's type, so the term must stand where its type is known.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AN {
    Var(V),
    /// A global name, unique in the whole library, and its levels as text ("u, v + 1", or "" for none). The name _ is a term left to antt.
    Global(Sym, Sym),
    App(A, A),
    /// f {x = a} or f ⦃x = a⦄
    Named(A, Mode, Sym, A),
    /// Checked only. It also binds a variable of the interval.
    Lam(V, A),
    Pi(V, A, A),
    /// (x : A) × B
    Sigma(V, A, A),
    /// The type (_ to leave it out), the value and the body.
    Let(V, A, A, A),
    /// A type and a term of that type. It prints as let a : T = e in a.
    Ann(A, A),
    Proj(A, Sym),
    /// Checked only. A list of labels and a list of terms.
    Record(List, List),
    /// Checked only.
    Tuple(List),
    /// Type at a level as text
    Univ(Sym),
    /// Checked only. An index into Out::nats.
    Nat(u32),
    /// 0 or 1 of the interval
    Dim(u8),
    /// coe r s (i. A) a, with the list r, s, A, a
    Coe(V, List),
    /// unfold … in e. The number is the key by which print::Opts gives the names.
    Unfold(u32, A),
    /// elim x as motives [ cases ]. The motives are λs, and the cases are Case nodes.
    Elim(A, List, List),
    /// The constructor (a Global, printed without levels, or _ for all others), a shape, and the body under one Lam for each letter of the shape:
    /// x is a field, r a recursive field, and h (right after an r) its hypothesis. So "xrh" prints as c a (t → ih) ↦ body.
    Case(A, Sym, A),
    /// λ (x : T). body
    TLam(V, A, A),
}

/// No term. It is never a part of a node.
pub const NONE: A = u32::MAX;
/// Ann(t, Unfold(OPTIONAL, e)) is checked only: it prints as e, and with the type t only where a let binds it.
pub const OPTIONAL: u32 = u32::MAX;
/// Ann(t, Unfold(STATED, e)) is e, and a let of e states the type t. Unfold(INLINE, e) is e, which no let binds.
pub const STATED: u32 = u32::MAX - 1;
pub const INLINE: u32 = u32::MAX - 2;
pub struct Var {
    pub hint: Sym,
    /// Twice the level of the Lean local that the variable stands for, and one more for that local's code (README.md), so inner binders are deeper.
    /// A variable of the interval has twice the level where its line starts, and those of ind.rs's own terms have 0.
    pub depth: u32,
}

#[derive(Default)]
pub struct Out {
    pub nodes: Vec<AN>,
    table: Map<AN, A>,
    syms: Vec<String>,
    symtable: Map<String, Sym>,
    pub lists: Vec<Vec<u32>>,
    listtable: Map<Vec<u32>, List>,
    pub nats: Vec<Big>,
    pub vars: Vec<Var>,
    /// The steps that kernel.rs took for the item.
    pub steps: u64,
    /// The variables for which subst has put terms.
    pub replaced: Set<V>,
    depths: Vec<u32>,
    tree_sizes: Vec<u32>,
}
impl Out {
    pub fn n(&self, a: A) -> AN { self.nodes[a as usize] }
    /// Calls f on the terms directly below a node, and gives the variable that the node is or binds.
    pub fn parts(&self, n: AN, mut f: impl FnMut(A)) -> Option<V> {
        let l = |l: List| self.lists[l as usize].iter().copied();
        match n {
            AN::Var(v) => return Some(v),
            AN::App(a, b) | AN::Named(a, _, _, b) | AN::Ann(a, b) | AN::Case(a, _, b) => { f(a); f(b) }
            AN::Lam(v, b) => { f(b); return Some(v) }
            AN::Pi(v, a, b) | AN::Sigma(v, a, b) | AN::TLam(v, a, b) => { f(a); f(b); return Some(v) }
            AN::Let(v, a, b, c) => { f(a); f(b); f(c); return Some(v) }
            AN::Proj(a, _) | AN::Unfold(_, a) => f(a),
            AN::Record(_, x) | AN::Tuple(x) => l(x).for_each(f),
            AN::Coe(v, x) => { l(x).for_each(f); return Some(v) }
            AN::Elim(a, x, y) => { f(a); l(x).chain(l(y)).for_each(f) }
            _ => {}
        }
        None
    }
    /// The greatest depth of a variable in a, free or bound.
    pub fn depth(&self, a: A) -> u32 { self.depths[a as usize] }
    /// The number of nodes, a shared one counted at each use.
    pub fn tree_size(&self, a: A) -> u32 { self.tree_sizes[a as usize] }
    /// The number of different nodes in the terms.
    pub fn dag_size(&self, ts: &[A]) -> usize {
        let (mut seen, mut todo) = (Set::default(), ts.to_vec());
        while let Some(a) = todo.pop() { if seen.insert(a) { self.parts(self.n(a), |x| todo.push(x)); } }
        seen.len()
    }
    /// Is v free in a? A binder of v is skipped whole, with its type and a let's value.
    pub fn is_free(&self, v: V, a: A) -> bool {
        let (mut seen, mut todo, mut parts) = (Set::default(), vec![a], vec![]);
        while let Some(a) = todo.pop() {
            if !seen.insert(a) { continue }
            if self.n(a) == AN::Var(v) { return true }
            if self.parts(self.n(a), |x| parts.push(x)) != Some(v) { todo.append(&mut parts) } else { parts.clear() }
        }
        false
    }
    /// The variables that occur in the terms, free or bound.
    pub fn variables(&self, ts: &[A]) -> Set<V> {
        let (mut r, mut seen, mut todo) = (Set::default(), Set::default(), ts.to_vec());
        while let Some(a) = todo.pop() {
            if !seen.insert(a) { continue }
            if let AN::Var(v) = self.n(a) { r.insert(v); }
            self.parts(self.n(a), |x| todo.push(x));
        }
        r
    }
    pub fn optional(&mut self, t: A, e: A) -> A { let e = self.mk(AN::Unfold(OPTIONAL, e)); self.mk(AN::Ann(t, e)) }
    pub fn is_optional(&self, a: A) -> bool { matches!(self.n(a), AN::Ann(_, e) if matches!(self.n(e), AN::Unfold(OPTIONAL, _))) }
    pub fn inferable(&self, a: A) -> bool {
        if self.is_optional(a) { return false }
        match self.n(a) {
            AN::Var(_) | AN::Global(..) | AN::Ann(..) | AN::Pi(..) | AN::Sigma(..) | AN::Univ(_) | AN::Coe(..) | AN::Elim(..) => true,
            AN::App(f, _) | AN::Named(f, ..) | AN::Proj(f, _) | AN::Let(_, _, _, f) | AN::TLam(_, _, f) => self.inferable(f),
            _ => false,
        }
    }
    /// Variable 0, which no term mentions.
    pub fn blank(&mut self) -> V { if self.vars.is_empty() { self.new_var("_", 0); } 0 }
    pub fn nat(&mut self, n: Big) -> A {
        let k = self.nats.iter().position(|m| *m == n).unwrap_or_else(|| { self.nats.push(n); self.nats.len() - 1 });
        self.mk(AN::Nat(k as u32))
    }
    pub fn mk(&mut self, n: AN) -> A {
        if let Some(&a) = self.table.get(&n) { return a }
        let (mut d, mut s) = (0, 1u32);
        let v = self.parts(n, |x| { d = d.max(self.depths[x as usize]); s = s.saturating_add(self.tree_sizes[x as usize]) });
        self.tree_sizes.push(s);
        self.depths.push(d.max(v.map_or(0, |v| self.vars[v as usize].depth)));
        self.nodes.push(n);
        self.table.insert(n, self.nodes.len() as A - 1);
        self.nodes.len() as A - 1
    }
    pub fn sym(&mut self, s: &str) -> Sym {
        if let Some(&i) = self.symtable.get(s) { return i }
        self.syms.push(s.into());
        self.symtable.insert(s.into(), self.syms.len() as Sym - 1);
        self.syms.len() as Sym - 1
    }
    pub fn known(&self, n: AN) -> Option<A> { self.table.get(&n).copied() }
    pub fn known_sym(&self, s: &str) -> Option<Sym> { self.symtable.get(s).copied() }
    pub fn text(&self, s: Sym) -> &str { &self.syms[s as usize] }
    pub fn list(&mut self, xs: &[u32]) -> List {
        if let Some(&i) = self.listtable.get(xs) { return i }
        self.lists.push(xs.to_vec());
        self.listtable.insert(xs.to_vec(), self.lists.len() as List - 1);
        self.lists.len() as List - 1
    }
    pub fn new_var(&mut self, hint: &str, depth: u32) -> V {
        if self.vars.is_empty() && hint != "_" { self.blank(); }
        let hint = self.sym(hint);
        self.vars.push(Var { hint, depth });
        self.vars.len() as V - 1
    }
    pub fn var(&mut self, v: V) -> A { self.mk(AN::Var(v)) }
    pub fn global(&mut self, name: &str, levels: &str) -> A { let (n, l) = (self.sym(name), self.sym(levels)); self.mk(AN::Global(n, l)) }
    pub fn app(&mut self, f: A, x: A) -> A { self.mk(AN::App(f, x)) }
    pub fn apps(&mut self, f: A, xs: &[A]) -> A { xs.iter().fold(f, |f, &x| self.app(f, x)) }
    pub fn call(&mut self, name: &str, levels: &str, xs: &[A]) -> A { let f = self.global(name, levels); self.apps(f, xs) }
    /// x ≡ y in the type t
    pub fn path(&mut self, levels: &str, t: A, x: A, y: A) -> A { let f = self.global("◌≡◌", levels); let f = self.named(f, Mode::Implicit, "A", t); self.apps(f, &[x, y]) }
    pub fn named(&mut self, f: A, m: Mode, x: &str, a: A) -> A { if m == Mode::Explicit { return self.app(f, a) } let x = self.sym(x); self.mk(AN::Named(f, m, x, a)) }
    pub fn lam(&mut self, v: V, b: A) -> A { self.mk(AN::Lam(v, b)) }
    pub fn lams(&mut self, vs: &[V], b: A) -> A { vs.iter().rev().fold(b, |b, &v| self.lam(v, b)) }
    pub fn proj(&mut self, a: A, l: &str) -> A { let l = self.sym(l); self.mk(AN::Proj(a, l)) }
    pub fn tuple(&mut self, xs: &[A]) -> A { let l = self.list(xs); self.mk(AN::Tuple(l)) }
    pub fn elim(&mut self, x: A, motives: &[A], cases: &[A]) -> A { let (m, c) = (self.list(motives), self.list(cases)); self.mk(AN::Elim(x, m, c)) }
    pub fn case(&mut self, ctor: A, shape: &str, vars: &[V], body: A) -> A { let (s, b) = (self.sym(shape), self.lams(vars, body)); self.mk(AN::Case(ctor, s, b)) }
    pub fn univ(&mut self, l: &str) -> A { let l = self.sym(l); self.mk(AN::Univ(l)) }
    /// a with the terms of `by` for its variables, whose depths are at least low. The caller sees to it that no binder in a captures a variable of these terms.
    /// Where a λ comes to stand at the head of an application, the application is reduced.
    pub fn subst(&mut self, a: A, by: &Map<V, A>, low: u32, seen: &mut Map<A, A>) -> A {
        if seen.is_empty() { self.replaced.extend(by.keys()) }
        if self.depth(a) < low || by.is_empty() { return a }
        if let Some(&r) = seen.get(&a) { return r }
        deep();
        macro_rules! go { ($x:expr) => { self.subst($x, by, low, seen) } }
        let n = self.n(a);
        // A binder of one of the variables hides it in its scope.
        if let Some(v) = self.parts(n, |_| {}).filter(|v| by.contains_key(v) && !matches!(n, AN::Var(_))) {
            let mut less = by.clone();
            less.remove(&v);
            let inner = |o: &mut Out, b| o.subst(b, &less, low, &mut Map::default());
            let n = match n {
                AN::Lam(v, b) => AN::Lam(v, inner(self, b)),
                AN::TLam(v, t, b) => AN::TLam(v, go!(t), inner(self, b)),
                AN::Pi(v, t, b) => AN::Pi(v, go!(t), inner(self, b)),
                AN::Sigma(v, t, b) => AN::Sigma(v, go!(t), inner(self, b)),
                AN::Let(v, t, e, b) => AN::Let(v, go!(t), go!(e), inner(self, b)),
                AN::Coe(v, l) => { let xs = self.lists[l as usize].clone(); let xs = [xs[0], xs[1], inner(self, xs[2]), go!(xs[3])]; AN::Coe(v, self.list(&xs)) }
                _ => unreachable!(),
            };
            let r = self.mk(n);
            seen.insert(a, r);
            return r;
        }
        let n = match n {
            AN::Var(v) => { let r = by.get(&v).copied().unwrap_or(a); seen.insert(a, r); return r }
            AN::App(f, x) => {
                let (g, x) = (go!(f), go!(x));
                if let (AN::Lam(v, b), true) = (self.n(g), g != f) {
                    let d = self.vars[v as usize].depth;
                    let r = self.subst(b, &[(v, x)].into_iter().collect(), d, &mut Map::default());
                    seen.insert(a, r);
                    return r;
                }
                AN::App(g, x)
            }
            n => self.map(n, &mut |o, x| o.subst(x, by, low, seen)),
        };
        let r = self.mk(n);
        seen.insert(a, r);
        r
    }
    /// A new node, which is not looked up.
    pub fn push(&mut self, n: AN) -> A { self.nodes.push(n); self.nodes.len() as A - 1 }
    /// Keeps only what the roots reach, with f for each application f x that is gone, and numbers it anew. No term can be made afterward but by push.
    pub fn keep(&mut self, roots: &mut [&mut A], gone: &[bool]) {
        let (old, lists) = (std::mem::take(&mut self.nodes), std::mem::take(&mut self.lists));
        let mut to = vec![NONE; old.len()];
        for r in roots.iter() { to[**r as usize] = 0 }
        std::mem::swap(&mut self.lists, &mut { lists.clone() });
        for a in (0..old.len()).rev() {
            if to[a] == NONE { continue }
            match old[a] { AN::App(f, _) | AN::Named(f, ..) if gone[a] => to[f as usize] = 0, n => { self.parts(n, |x| to[x as usize] = 0); } }
        }
        (self.table, self.listtable, self.depths, self.tree_sizes) = Default::default();
        self.lists.clear();
        for a in 0..old.len() {
            if to[a] == NONE { continue }
            let all = |o: &mut Out, l: List, terms: bool| { let xs: Vec<u32> = lists[l as usize].iter().map(|&x| if terms { to[x as usize] } else { x }).collect(); o.list(&xs) };
            let n = match old[a] {
                AN::App(f, _) | AN::Named(f, ..) if gone[a] => { to[a] = to[f as usize]; continue }
                AN::Record(l, xs) => AN::Record(all(self, l, false), all(self, xs, true)),
                AN::Tuple(xs) => AN::Tuple(all(self, xs, true)),
                AN::Coe(v, xs) => AN::Coe(v, all(self, xs, true)),
                AN::Elim(x, ms, cs) => AN::Elim(to[x as usize], all(self, ms, true), all(self, cs, true)),
                AN::Case(c, s, b) => AN::Case(to[c as usize], s, to[b as usize]),
                n => self.map(n, &mut |_, x| to[x as usize]),
            };
            to[a] = self.mk(n);
        }
        for r in roots.iter_mut() { **r = to[**r as usize] }
        (self.table, self.listtable, self.symtable, self.depths, self.tree_sizes) = Default::default();
        self.nodes.shrink_to_fit();
    }
    /// The node with f applied to each of its parts.
    pub fn map(&mut self, n: AN, f: &mut dyn FnMut(&mut Out, A) -> A) -> AN {
        macro_rules! go { ($x:expr) => { f(self, $x) } }
        macro_rules! all { ($l:expr) => {{ let xs: Vec<A> = self.lists[$l as usize].clone().into_iter().map(|x| go!(x)).collect(); self.list(&xs) }} }
        match n {
            AN::App(g, x) => AN::App(go!(g), go!(x)),
            AN::Named(g, m, s, x) => AN::Named(go!(g), m, s, go!(x)),
            AN::Lam(v, b) => AN::Lam(v, go!(b)),
            AN::TLam(v, t, b) => AN::TLam(v, go!(t), go!(b)),
            AN::Pi(v, t, b) => AN::Pi(v, go!(t), go!(b)),
            AN::Sigma(v, t, b) => AN::Sigma(v, go!(t), go!(b)),
            AN::Let(v, t, e, b) => AN::Let(v, go!(t), go!(e), go!(b)),
            AN::Ann(t, e) => AN::Ann(go!(t), go!(e)),
            AN::Proj(x, l) => AN::Proj(go!(x), l),
            AN::Record(l, xs) => AN::Record(l, all!(xs)),
            AN::Tuple(xs) => AN::Tuple(all!(xs)),
            AN::Coe(v, xs) => AN::Coe(v, all!(xs)),
            AN::Unfold(k, x) => AN::Unfold(k, go!(x)),
            AN::Elim(x, ms, cs) => AN::Elim(go!(x), all!(ms), all!(cs)),
            AN::Case(c, s, b) => AN::Case(c, s, go!(b)),
            n => n,
        }
    }
}

/// A binder of a signature.
#[derive(Clone)]
pub struct Binder { pub mode: Mode, pub name: String, pub var: V, pub ty: A }
#[derive(Clone)]
pub enum Body {
    Term(A),
    /// No body, because it wasn't asked for or its translation failed.
    Hole,
    /// The fields, each with its label, variable and type. All binders are parameters.
    Record(Vec<(String, V, A)>),
    /// The first `params` binders are parameters, and the rest are indices.
    Data { params: usize, ctors: Vec<(String, A)> },
}
/// One AnTT declaration.
#[derive(Clone)]
pub struct Slot {
    pub name: String,
    /// The Lean name, or "" for a lemma that the translator cut out of a proof.
    pub lean: String,
    /// "thm", "aux" (such a lemma), "def", "opaque" (Lean's opaque constant) or "data".
    pub kind: &'static str,
    pub levels: Vec<String>, pub binders: Vec<Binder>, pub result: A, pub body: Body,
    pub abbrev: bool,
    /// The definitions that antt may unfold while it checks the body.
    pub unfolding: Vec<String>,
    /// Neighbors with the same nonzero number form one mutual block.
    pub mutual: u32,
}
