// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! AnTT's terms, hash-consed in one arena for each thread, with named variables.
use crate::big::Big;
use crate::util::*;

pub type A = u32;
/// An interned string.
pub type Sym = u32;
/// A variable. Two binders with one V bind the same thing at the same type, so terms over it can be shared.
pub type V = u32;
pub type List = u32;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Mode { Explicit, Implicit, Inst }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AN {
    Var(V),
    /// A global name (unique over the tree, base included) and its levels as text, "" if it has none: "u, v + 1".
    Global(Sym, Sym),
    App(A, A),
    /// f {x = a} or f ⦃x = a⦄
    Named(A, Mode, Sym, A),
    /// Checked only. Also binds a dimension.
    Lam(V, A),
    Pi(Mode, V, A, A),
    /// (x : A) × B, always binary
    Sigma(V, A, A),
    Let(V, A, A, A),
    /// type, term: a typed let that gives the term back
    Ann(A, A),
    Proj(A, Sym),
    /// Checked only. A list of labels and a list of terms.
    Record(List, List),
    /// Checked only.
    Tuple(List),
    /// Type at a level as text
    Univ(Sym),
    /// Checked only, so it prints as it stands; where it must be inferred it is under Ann.
    Nat(u32),
    /// 0 or 1 of the interval
    Dim(u8),
    /// coe r s (i. A) a; the list is r, s, A, a
    Coe(V, List),
    /// A proof, with a key for Opts::unfold.
    Unfold(u32, A),
    Hole,
    /// elim scrutinee as motives [ cases ]; inferred. The motives are terms (λs), the cases Case nodes.
    Elim(A, List, List),
    /// The constructor (a Global, its levels not printed), a shape and the body under one Lam for each letter of the shape:
    /// x a field or a dimension, r a recursive field, h (right after an r) its hypothesis. So "xrh" is c a (t → ih) ↦ body.
    Case(A, Sym, A),
    /// Text with holes, one for each term of the list. The first character is i (inferred) or c (checked only) and is not printed.
    /// $ is the term as an atom; $. is a Lam as "x. body"; $g is a Global's bare name; $, is the term without brackets. Nothing is shared out of a hole behind a ↦.
    Raw(Sym, List),
    /// λ (x : T). body
    TLam(V, A, A),
    /// A Global or a numeral at which something was left out: an index into Out::sites.
    Site(u32, A),
    /// A rule's answer (dec.rs): an index into Out::sites.
    Mark(u32, A),
    /// let instance x' = x in body
    Inst(V, A),
}

/// Names with explicit arguments, the heads that the library's statements have in their place, and the label of the first argument if that is implicit.
pub const HEADS: [(&str, &str, &str); 10] = [("Path", "◌≡◌", "A"), ("Allᵖ", "∀ᵖ", "α"), ("Existsᵖ", "∃ᵖ", "α"), ("Eqᵖ", "◌≡ᵖ◌", "A"), ("Andᵖ", "◌∧ᵖ◌", ""), ("Orᵖ", "◌∨ᵖ◌", ""), ("Iffᵖ", "◌↔ᵖ◌", ""), ("Notᵖ", "¬ᵖ◌", ""), ("Trueᵖ", "⊤ᵖ", ""), ("Falseᵖ", "⊥ᵖ", "")];
pub const NONE: A = u32::MAX;
/// Ann(t, Unfold(OPT, e)) is checked only: it prints as e, and with its type where it is shared.
pub const OPT: u32 = u32::MAX;
/// Unfold(INT, e) opens the sealed ℤ for e.
pub const INT: u32 = u32::MAX - 1;
/// Ann(t, Unfold(STATED, e)) is e, and a let of e states the type t. Unfold(INLINE, e) is e, which no let binds.
pub const STATED: u32 = u32::MAX - 3;
pub const INLINE: u32 = u32::MAX - 4;
pub const INT_HANDLE: &str = "Int-computes";
pub struct Var { pub hint: Sym, /// rises along every scope
    pub depth: u32,
    /// Its type if known, else NONE: with it a repeated λ can be shared, as λ (x : T). e
    pub ty: A }

#[derive(Default)]
pub struct Out {
    pub nodes: Vec<AN>,
    /// The greatest depth of a free variable is not kept: the printer computes what it needs.
    table: Map<AN, A>,
    pub syms: Vec<String>,
    symtable: Map<String, Sym>,
    pub lists: Vec<Vec<u32>>,
    listtable: Map<Vec<u32>, List>,
    pub nats: Vec<Big>,
    pub vars: Vec<Var>,
    depths: Vec<u32>,
    trees: Vec<u32>,
    /// The variables for which subst has put terms.
    pub replaced: Set<V>,
    /// The item's levels, and how they are printed
    pub levels: Vec<(String, String)>,
    /// Parameters that Lean's text does not name
    pub anon: Set<V>,
    /// The key of the exact term, and whether the call needs its type from outside.
    pub sites: Vec<(u64, bool)>,
    /// The proofs whose forms stand where antt refuses them, in the last readable text.
    pub refused: Vec<A>,
    /// inst::call_of's answers.
    pub full: Map<A, A>,
    /// note.rs: what may stand for a term where its type is known.
    pub alts: Map<A, A>,
    /// note.rs: how an instance reads where it is written.
    pub written: Map<A, A>,
    /// note.rs: how a call reads if its instance has to be written.
    pub shown: Map<A, A>,
}
impl Out {
    pub fn n(&self, a: A) -> AN { deep(); self.nodes[a as usize] }
    /// The terms directly below a node, and the variable that it names or binds.
    pub fn parts(&self, n: AN, mut f: impl FnMut(A)) -> Option<V> {
        let l = |l: List| self.lists[l as usize].iter().copied();
        match n {
            AN::Var(v) => return Some(v),
            AN::App(a, b) | AN::Named(a, _, _, b) | AN::Ann(a, b) | AN::Case(a, _, b) => { f(a); f(b) }
            AN::Lam(v, b) | AN::Inst(v, b) => { f(b); return Some(v) }
            AN::Pi(_, v, a, b) | AN::Sigma(v, a, b) | AN::TLam(v, a, b) => { f(a); f(b); return Some(v) }
            AN::Let(v, a, b, c) => { f(a); f(b); f(c); return Some(v) }
            AN::Proj(a, _) | AN::Unfold(_, a) | AN::Site(_, a) | AN::Mark(_, a) => f(a),
            AN::Record(_, x) | AN::Tuple(x) | AN::Raw(_, x) => l(x).for_each(f),
            AN::Coe(v, x) => { l(x).for_each(f); return Some(v) }
            AN::Elim(a, x, y) => { f(a); l(x).chain(l(y)).for_each(f) }
            _ => {}
        }
        None
    }
    /// The greatest depth of a variable in a, free or bound.
    pub fn depth(&self, a: A) -> u32 { self.depths[a as usize] }
    /// The size as a tree.
    pub fn tree(&self, a: A) -> u32 { self.trees[a as usize] }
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
    /// The variables that stand in the terms, free or bound.
    pub fn variables(&self, ts: &[A]) -> Set<V> {
        let (mut r, mut seen, mut todo) = (Set::default(), Set::default(), ts.to_vec());
        while let Some(a) = todo.pop() {
            if !seen.insert(a) { continue }
            if let AN::Var(v) = self.n(a) { r.insert(v); }
            self.parts(self.n(a), |x| todo.push(x));
        }
        r
    }
    pub fn optional(&mut self, t: A, e: A) -> A { let e = self.mk(AN::Unfold(OPT, e)); self.mk(AN::Ann(t, e)) }
    pub fn is_optional(&self, a: A) -> bool { matches!(self.n(a), AN::Ann(_, e) if matches!(self.n(e), AN::Unfold(OPT, _))) }
    pub fn inferable(&self, a: A) -> bool {
        if self.is_optional(a) { return false }
        match self.n(a) {
            AN::Var(_) | AN::Global(..) | AN::Ann(..) | AN::Pi(..) | AN::Sigma(..) | AN::Univ(_) | AN::Coe(..) => true,
            AN::App(f, _) | AN::Named(f, ..) | AN::Proj(f, _) | AN::Let(_, _, _, f) | AN::Mark(_, f) | AN::Inst(_, f) | AN::TLam(_, _, f) => self.inferable(f),
            AN::Elim(_, m, _) => !self.lists[m as usize].is_empty(),
            AN::Raw(s, _) => self.text(s).starts_with('i'),
            _ => false,
        }
    }
    /// A variable that no term names.
    pub fn blank(&mut self) -> V { if self.vars.is_empty() { self.new_var("_", 0); } 0 }
    pub fn nat(&mut self, n: Big) -> A {
        let k = self.nats.iter().position(|m| *m == n).unwrap_or_else(|| { self.nats.push(n); self.nats.len() - 1 });
        self.mk(AN::Nat(k as u32))
    }
    pub fn mk(&mut self, n: AN) -> A {
        if let Some(&a) = self.table.get(&n) { return a }
        let (mut d, mut s) = (0, 1u32);
        let v = self.parts(n, |x| { d = d.max(self.depths[x as usize]); s = s.saturating_add(self.trees[x as usize]) });
        self.trees.push(s);
        self.depths.push(d.max(v.map_or(0, |v| self.vars[v as usize].depth)));
        self.nodes.push(n);
        self.table.insert(n, self.nodes.len() as A - 1);
        self.nodes.len() as A - 1
    }
    /// Marks the terms that name one of these globals. A global that is made later under such a name is another term.
    pub fn retire(&mut self, names: &[String]) -> Vec<bool> {
        let syms: Vec<Sym> = names.iter().filter_map(|n| self.symtable.remove(n)).collect();
        let mut r = Vec::with_capacity(self.nodes.len());
        for &n in &self.nodes { let mut b = matches!(n, AN::Global(g, _) if syms.contains(&g)); self.parts(n, |x| b |= x != NONE && r[x as usize]); r.push(b) }
        r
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
    pub fn new_var(&mut self, hint: &str, depth: u32) -> V { if self.vars.is_empty() && hint != "_" { self.new_var("_", 0); } let hint = self.sym(hint); self.vars.push(Var { hint, depth, ty: NONE }); self.vars.len() as V - 1 }
    pub fn var(&mut self, v: V) -> A { self.mk(AN::Var(v)) }
    pub fn global(&mut self, name: &str, levels: &str) -> A { let (n, l) = (self.sym(name), self.sym(levels)); self.mk(AN::Global(n, l)) }
    pub fn app(&mut self, f: A, x: A) -> A { self.mk(AN::App(f, x)) }
    pub fn apps(&mut self, f: A, xs: &[A]) -> A { xs.iter().fold(f, |f, &x| self.app(f, x)) }
    pub fn call(&mut self, name: &str, levels: &str, xs: &[A]) -> A { let f = self.global(name, levels); self.apps(f, xs) }
    pub fn named(&mut self, f: A, m: Mode, x: &str, a: A) -> A { if m == Mode::Explicit { return self.app(f, a) } let x = self.sym(x); self.mk(AN::Named(f, m, x, a)) }
    pub fn lam(&mut self, v: V, b: A) -> A { self.mk(AN::Lam(v, b)) }
    pub fn lams(&mut self, vs: &[V], b: A) -> A { vs.iter().rev().fold(b, |b, &v| self.lam(v, b)) }
    pub fn proj(&mut self, a: A, l: &str) -> A { let l = self.sym(l); self.field(a, l) }
    /// a.l, or the field itself if a is a record that is written out and checked only.
    pub fn field(&mut self, a: A, l: Sym) -> A {
        if let (AN::Ann(_, e), true) = (self.n(a), self.is_optional(a)) {
            let AN::Unfold(_, e) = self.n(e) else { unreachable!() };
            if let AN::Record(ls, xs) = self.n(e) { if let Some(k) = self.lists[ls as usize].iter().position(|&x| x == l).filter(|_| matches!(self.text(l), "carrier" | "coded")) { return self.lists[xs as usize][k] } }
        }
        self.mk(AN::Proj(a, l))
    }
    pub fn tuple(&mut self, xs: &[A]) -> A { let l = self.list(xs); self.mk(AN::Tuple(l)) }
    pub fn elim(&mut self, x: A, motives: &[A], cases: &[A]) -> A { let (m, c) = (self.list(motives), self.list(cases)); self.mk(AN::Elim(x, m, c)) }
    /// vars in the order of the shape
    pub fn case(&mut self, ctor: A, shape: &str, vars: &[V], body: A) -> A { let (s, b) = (self.sym(shape), self.lams(vars, body)); self.mk(AN::Case(ctor, s, b)) }
    pub fn raw(&mut self, text: &str, xs: &[A]) -> A { let (s, l) = (self.sym(text), self.list(xs)); self.mk(AN::Raw(s, l)) }
    /// The number of different nodes in the terms.
    pub fn dag_size(&self, ts: &[A]) -> usize {
        let (mut seen, mut todo) = (Set::default(), ts.to_vec());
        while let Some(a) = todo.pop() { if seen.insert(a) { self.parts(self.n(a), |x| todo.push(x)); } }
        seen.len()
    }
    /// A new node, which is not looked up.
    pub fn push(&mut self, n: AN) -> A { self.nodes.push(n); self.nodes.len() as A - 1 }
    /// Keeps only what the roots reach, with f for each application f x that is gone, and numbers it anew. No term can be made afterward but by push.
    /// The names of Base.Exact.Explicit give way to the heads that they abbreviate, which the library's statements have.
    pub fn keep(&mut self, roots: &mut [&mut A], gone: &[bool]) {
        let heads: Map<Sym, (Sym, Sym)> = HEADS.iter().filter_map(|h| Some((*self.symtable.get(h.0)?, (h.1, h.2)))).collect::<Vec<_>>().into_iter().map(|(s, h)| (s, (self.sym(h.0), self.sym(h.1)))).collect();
        let (old, lists) = (std::mem::take(&mut self.nodes), self.lists.clone());
        let mut to = vec![NONE; old.len()];
        for r in roots.iter() { to[**r as usize] = 0 }
        for v in &self.vars { if v.ty != NONE { to[v.ty as usize] = 0 } }
        for a in (0..old.len()).rev() {
            if to[a] == NONE { continue }
            match old[a] { AN::App(f, _) | AN::Named(f, ..) if gone[a] => to[f as usize] = 0, n => { self.parts(n, |x| to[x as usize] = 0); } }
        }
        (self.table, self.listtable, self.depths, self.trees) = Default::default();
        self.lists.clear();
        for a in 0..old.len() {
            if to[a] == NONE { continue }
            let all = |o: &mut Out, l: List, terms: bool| { let xs: Vec<u32> = lists[l as usize].iter().map(|&x| if terms { to[x as usize] } else { x }).collect(); o.list(&xs) };
            let n = match old[a] {
                AN::App(f, _) | AN::Named(f, ..) if gone[a] => { to[a] = to[f as usize]; continue }
                AN::Global(g, l) if heads.get(&g).is_some_and(|h| self.text(h.1).is_empty()) => AN::Global(heads[&g].0, l),
                AN::App(f, x) if matches!(old[f as usize], AN::Global(g, _) if heads.get(&g).is_some_and(|h| !self.text(h.1).is_empty())) => {
                    let AN::Global(g, l) = old[f as usize] else { unreachable!() };
                    AN::Named(self.mk(AN::Global(heads[&g].0, l)), Mode::Implicit, heads[&g].1, to[x as usize])
                }
                AN::Record(l, xs) => AN::Record(all(self, l, false), all(self, xs, true)),
                AN::Tuple(xs) => AN::Tuple(all(self, xs, true)),
                AN::Raw(s, xs) => AN::Raw(s, all(self, xs, true)),
                AN::Coe(v, xs) => AN::Coe(v, all(self, xs, true)),
                AN::Elim(x, ms, cs) => AN::Elim(to[x as usize], all(self, ms, true), all(self, cs, true)),
                AN::Case(c, s, b) => AN::Case(to[c as usize], s, to[b as usize]),
                n => self.map(n, &mut |_, x| to[x as usize]),
            };
            to[a] = self.mk(n);
        }
        for r in roots.iter_mut() { **r = to[**r as usize] }
        for v in &mut self.vars { if v.ty != NONE { v.ty = to[v.ty as usize] } }
        (self.table, self.listtable, self.symtable, self.depths, self.trees, self.full, self.alts, self.written, self.shown) = Default::default();
        self.nodes.shrink_to_fit();
    }
    pub fn univ(&mut self, l: &str) -> A { let l = self.sym(l); self.mk(AN::Univ(l)) }
}

/// A binder of a signature.
#[derive(Clone)]
pub struct Binder { pub mode: Mode, pub name: String, pub var: V, pub ty: A }
#[derive(Clone)]
pub enum Body {
    /// name binders = term
    Term(A),
    Hole,
    /// parameters are the binders; fields
    Record(Vec<(String, V, A)>),
    /// the first n binders are parameters; constructors with their types (Π with modes)
    Data { params: usize, ctors: Vec<(String, A)> },
}
/// One AnTT declaration.
#[derive(Clone)]
pub struct Slot {
    pub name: String, pub lean: String, pub kind: &'static str,
    pub levels: Vec<String>, pub binders: Vec<Binder>, pub result: A, pub body: Body,
    pub abbrev: bool, pub instance: bool,
    /// AnTT names for the unfolding line
    pub unfolding: Vec<String>,
    /// Slots with the same nonzero number form one mutual block.
    pub mutual: u32,
}
