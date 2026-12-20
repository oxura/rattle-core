// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! AnTT text from out.rs's slots. A subterm that would print more than once under the binder of its innermost variable is bound there by a let.
use crate::out::*;
use crate::util::*;
use std::fmt::Write;
use std::rc::Rc;

pub struct Opts<'a> {
    /// The names for Unfold(k, e); none: e alone.
    pub unfold: &'a dyn Fn(u32) -> Vec<String>,
    /// A body, and a part of a signature, shorter than this as a tree is printed as a tree.
    pub body_tree: u32,
    pub sig_tree: u32,
    /// The least size of a shared term.
    pub share: u32,
    /// What a let costs, in characters.
    pub cost: f64,
    /// A function with its first arguments may be shared.
    pub partial: u32,
    /// A let stands as near to its uses as it can.
    pub sink: bool,
    /// A text longer than this is a failure.
    pub limit: f64,
    /// Operators between their arguments, a last λ without brackets, and only the implicit binders that the body names.
    pub readable: bool,
    /// Types, instances and short data are not shared.
    pub loose: bool,
    /// l, r or n, and the precedence
    pub fixity: fn(&str) -> Option<(char, u16)>,
}
impl<'a> Opts<'a> {
    pub fn new(unfold: &'a dyn Fn(u32) -> Vec<String>) -> Self {
        Opts { unfold, body_tree: 300, sig_tree: 3000, share: 12, cost: 14.0, partial: 3, sink: false, limit: 3e8, readable: false, loose: false, fixity: |_| None }
    }
    pub fn readable(unfold: &'a dyn Fn(u32) -> Vec<String>, fixity: fn(&str) -> Option<(char, u16)>) -> Self {
        Opts { unfold, body_tree: 1500, sig_tree: 3000, share: 40, cost: 60.0, partial: 0, sink: true, limit: 1e7, readable: true, loose: false, fixity }
    }
}
#[derive(Default, Clone, Debug)]
pub struct Emitted {
    pub name: String, pub lean: String, pub kind: String,
    pub sig: String, pub body: String, pub term: String,
    /// What sig and body name, and what term names. Sorted; the slot's own names are left out.
    pub uses: Vec<String>, pub term_uses: Vec<String>,
    /// All that a data, record or mutual slot declares.
    pub names: Vec<String>,
    /// The printer has bound something by a let.
    pub shared: bool,
}

const INFER: u8 = 1; // antt infers its type
const TYPED: u8 = 2; // so it does if the λs at its head have types
const PINNED: u8 = 4; // holds a blank or a hole
const PRETYPE: u8 = 8;
#[derive(Clone, Copy)]
struct Info { fv: u32, size: u32, flags: u8 }
const ATOM: u32 = 1 << 31;
#[derive(Clone, Copy)]
struct Key { node: A, home: u32, kids: u32, n: u32, abs: f64, eff: f64, cand: bool, bound: bool, typed: bool, wall: bool, /** no let can stand around it */ tight: bool, /** what stands above all its uses, and how deep */ up: u32, deep: u32, /** the key of the type that its let states, or 0 */ states: u32 }
// Precedences
type Prec = u16;
const TOP: Prec = 0; const ARROW: Prec = 1; const TIMES: Prec = op(2); const APP: Prec = 9000; const ARG: Prec = 9001;
const fn op(p: u16) -> Prec { 10 + 2 * p }
const WIDTH: usize = 110;

struct P<'a> {
    o: &'a Out, opts: &'a Opts<'a>,
    info: Map<A, Info>,
    cells: Vec<(V, u32)>, celltab: Map<(V, u32), u32>, unions: Map<(u32, u32), u32>,
    unfolds: Map<u32, Rc<Vec<String>>>,
    /// The types of proofs
    globals: Set<&'a str>, more: Set<String>,
    // one root's graph
    keys: Vec<Key>, kids: Vec<u32>, post: Vec<u32>, memo: Map<(A, u32), u32>, lets: Map<u32, Vec<u32>>, letname: Map<u32, Rc<str>>, lettexts: Set<Rc<str>>,
    env: Map<V, (u32, u32)>, level: u32, wall: (u32, u32), stamp: u32, stamps: u32, homes: Vec<(u32, u32, u32)>, share: bool, /** only a tactic's calls at a hypothesis are shared */ calls: bool,
    /// The variables that are bound again in their own scope, and the variables of the types that were given to terms that are checked only.
    again: Set<V>, leaned: Vec<u32>,
    // names in scope
    name: Map<V, Rc<str>>, live: Map<Rc<str>, u32>, count: Map<Rc<str>, u32>, base: Map<Sym, Rc<str>>, trail: Vec<(Rc<str>, Rc<str>)>,
    uses: Set<String>, helpers: Vec<(V, A, A)>,
    /// Globals that a parameter hides, and their paths
    hidden: Map<String, String>, levels: Vec<(String, String)>,
    /// The data types being declared: they take no levels there.
    inside: Set<&'a str>,
    s: String, line: usize, indent: usize, who: &'a str, /** share, cost and partial for this root */ tune: (u32, f64, u32), /** the names that this λ has bound already */ beside: Vec<Rc<str>>, /** nothing follows the term that is opened next */ end: bool, /** how deep in ‖ ‖ and in ∣ ∣ */ bars: [u32; 2],
}

fn tactic(s: &str) -> bool { matches!(s, "_" | "hlevel" | "assumption" | "omega" | "simp" | "rw" | "rw⁻¹" | "grw" | "cc" | "grind" | "grind_qf" | "search" | "reify" | "first_of" | "vin" | "V" | "vproj" | "cap") }

impl<'a> P<'a> {
    fn new(o: &'a Out, opts: &'a Opts<'a>) -> Self {
        P { o, opts, info: Map::default(), cells: vec![(0, 0)], celltab: Map::default(), unions: Map::default(), unfolds: Map::default(), globals: Set::default(), more: Set::default(),
            keys: vec![], kids: vec![], post: vec![], memo: Map::default(), lets: Map::default(), letname: Map::default(), lettexts: Set::default(),
            env: Map::default(), level: 0, wall: (0, 0), stamp: 0, stamps: 0, homes: vec![], share: false, calls: false, again: Set::default(), leaned: vec![],
            name: Map::default(), live: Map::default(), count: Map::default(), base: Map::default(), trail: vec![], uses: Set::default(), helpers: vec![], hidden: Map::default(), levels: o.levels.clone(), inside: Set::default(), s: String::new(), line: 0, indent: 4, who: "", tune: (opts.share, opts.cost, opts.partial), beside: vec![], end: false, bars: [0; 2] }
    }
    fn list(&self, l: List) -> &'a [u32] { &self.o.lists[l as usize] }
    fn text(&self, s: Sym) -> &'a str { self.o.text(s) }

    // Sets of variables: shared lists, the greatest first. 0 is empty.
    fn cell(&mut self, v: V, rest: u32) -> u32 {
        let n = self.cells.len() as u32;
        let c = *self.celltab.entry((v, rest)).or_insert(n);
        if c == n { self.cells.push((v, rest)) }
        c
    }
    fn union(&mut self, a: u32, b: u32) -> u32 {
        if a == b || b == 0 { return a }
        if a == 0 { return b }
        let key = (a.min(b), a.max(b));
        if let Some(&r) = self.unions.get(&key) { return r }
        let ((v, x), (w, y)) = (self.cells[a as usize], self.cells[b as usize]);
        let r = if v == w { let r = self.union(x, y); self.cell(v, r) } else if v > w { let r = self.union(x, b); self.cell(v, r) } else { let r = self.union(a, y); self.cell(w, r) };
        self.unions.insert(key, r);
        r
    }
    fn has(&self, mut s: u32, v: V) -> bool {
        while s != 0 { let (w, r) = self.cells[s as usize]; if w <= v { return w == v } s = r }
        false
    }
    fn remove(&mut self, s: u32, v: V) -> u32 {
        if !self.has(s, v) { return s }
        let (w, r) = self.cells[s as usize];
        if w == v { return r }
        let r = self.remove(r, v);
        self.cell(w, r)
    }
    fn is_dim(&self, a: A) -> bool { matches!(self.o.n(a), AN::Global(g, _) if self.text(g) == "𝕀" || self.text(g) == "𝔽") }
    fn typed(&self, t: A) -> bool { t != NONE && !matches!(self.o.n(t), AN::Global(g, _) if matches!(self.text(g), "_" | "instance")) }
    /// A Let whose type is the word instance
    fn instance(&self, t: A) -> bool { t != NONE && matches!(self.o.n(t), AN::Global(g, _) if self.text(g) == "instance") }
    fn var_ty(&self, v: V) -> Option<A> { let t = self.o.vars[v as usize].ty; if t == NONE || self.is_dim(t) { None } else { Some(t) } }
    fn unfold_names(&mut self, k: u32) -> Rc<Vec<String>> {
        if let Some(r) = self.unfolds.get(&k) { return r.clone() }
        let r = Rc::new(if k == OPT { vec![] } else if k == INT { vec![INT_HANDLE.to_string()] } else { (self.opts.unfold)(k) });
        for x in r.iter() { self.more.insert(x.clone()); }
        self.unfolds.insert(k, r.clone());
        r
    }
    fn marked(&self, a: A) -> Option<(A, A)> {
        match self.o.n(a) { AN::Unfold(INLINE, e) => Some((NONE, e)), AN::Ann(t, e) => if let AN::Unfold(STATED, e) = self.o.n(e) { Some((t, e)) } else { None }, _ => None }
    }
    #[allow(unused_assignments)]
    fn info(&mut self, a: A) -> Info {
        if let Some(&i) = self.info.get(&a) { return i }
        if let Some((t, e)) = self.marked(a) {
            let i = self.info(e);
            if t != NONE { self.info(t); }
            self.info.insert(a, i);
            return i;
        }
        let (mut fv, mut size, mut pin) = (0u32, 0u32, 0u8);
        macro_rules! kid { ($x:expr, $more:expr) => {{ let i = self.info($x); fv = self.union(fv, i.fv); size = size.saturating_add(i.size).saturating_add($more); pin |= i.flags & PINNED; i.flags }}; }
        macro_rules! under { ($v:expr, $x:expr, $more:expr) => {{ let i = self.info($x); let f = self.remove(i.fv, $v); fv = self.union(fv, f); size = size.saturating_add(i.size).saturating_add($more); pin |= i.flags & PINNED; i.flags }}; }
        let both = INFER | TYPED;
        let flags = match self.o.n(a) {
            AN::Var(v) => { fv = self.cell(v, 0); size = 2; both }
            AN::Global(g, l) => {
                let (g, l) = (self.text(g), self.text(l));
                self.globals.insert(g);
                size = (g.len() + if l.is_empty() { 0 } else { l.len() + 3 }) as u32;
                if g == "_" || g == self.who { pin = PINNED }
                if tactic(g) || l.is_empty() && crate::names::is_ctor(g) || crate::dec_arith::by_goal(g) { 0 } else { both }
            }
            AN::App(f, x) => { let i = kid!(f, 2); kid!(x, 0); if i & INFER != 0 { both } else { 0 } }
            AN::Named(f, _, l, x) => { let i = kid!(f, 6 + self.text(l).len() as u32); kid!(x, 0); if i & INFER != 0 && !matches!(self.o.n(x), AN::Global(g, _) if self.text(g) == "sealed") { both } else { 0 } }
            AN::Lam(v, b) => {
                let i = under!(v, b, 6);
                match self.var_ty(v) { Some(t) => if self.info(t).flags & PINNED == 0 { i & TYPED } else { 0 }, None => 0 }
            }
            AN::TLam(v, t, b) => { kid!(t, 8); under!(v, b, 2) & both }
            AN::Mark(_, x) => kid!(x, 0) & !PINNED,
            AN::Inst(v, x) => { let i = kid!(x, 24); let c = self.cell(v, 0); fv = self.union(fv, c); i & !PINNED }
            AN::Site(k, x) => { let i = kid!(x, 0); pin = 0; if self.o.sites[k as usize].1 { 0 } else { i & both } }
            AN::Pi(_, v, t, b) | AN::Sigma(v, t, b) => { let i = kid!(t, 8); let j = under!(v, b, 0); if (i | j) & PRETYPE != 0 || self.is_dim(t) { PRETYPE } else if i & j & INFER != 0 { both } else { 0 } }
            AN::Let(v, t, e, b) => { if self.typed(t) { kid!(t, 3); } kid!(e, 12); under!(v, b, 0) & (both | PRETYPE) }
            AN::Ann(t, e) if self.o.is_optional(a) => { kid!(t, 0); size = 0; kid!(e, 0); TYPED }
            AN::Ann(t, e) => { kid!(t, 16); kid!(e, 0); both }
            AN::Proj(x, l) => { kid!(x, 2 + self.text(l).len() as u32); both }
            AN::Record(ls, xs) => { for (&l, &x) in self.list(ls).iter().zip(self.list(xs)) { kid!(x, 5 + self.text(l).len() as u32); } size = size.saturating_add(10); 0 }
            AN::Tuple(xs) => { for &x in self.list(xs) { kid!(x, 2); } 0 }
            AN::Univ(l) => { size = 5 + self.text(l).len() as u32; both }
            AN::Nat(_) | AN::Dim(_) => { size = 2; 0 }
            AN::Coe(v, l) => { let l = self.list(l); kid!(l[0], 10); kid!(l[1], 0); under!(v, l[2], 0); kid!(l[3], 0); both }
            AN::Unfold(k, e) => { let i = kid!(e, 0); if self.unfold_names(k).is_empty() { i & !PINNED } else { size = size.saturating_add(20); 0 } }
            AN::Hole => { size = 2; pin = PINNED; 0 }
            AN::Elim(x, ms, cs) => { kid!(x, 16); for &m in self.list(ms) { kid!(m, 2); } for &c in self.list(cs) { kid!(c, 3); } if self.list(ms).is_empty() || matches!(self.o.n(x), AN::Global(g, _) if self.text(g) == crate::wf::FUNCTION) { 0 } else { both } }
            AN::Case(c, _, b) => { let i = self.info(c); size = i.size; kid!(b, 2); 0 }
            AN::Raw(t, xs) => { let t = self.text(t); for &x in self.list(xs) { kid!(x, 1); } if t[1..].starts_with("rw ") || t[1..].starts_with("simp ") || t == "c$:" || t == "i$, " { pin = 0 } if t == "i$," { pin = PINNED } size = size.saturating_add(t.len() as u32); if t.starts_with('i') { both } else { 0 } }
        };
        let i = Info { fv, size, flags: flags | pin };
        self.info.insert(a, i);
        i
    }

    // The graph of one root: a key is a node under one binder of its innermost variable.
    fn home(&mut self, s: u32) -> (u32, u32) {
        if s == 0 { return (0, 0) }
        let h = self.homes[s as usize];
        if h.0 == self.stamp { return (h.1, h.2) }
        let (v, rest) = self.cells[s as usize];
        let e = self.env.get(&v).copied().unwrap_or((0, 0));
        let r = if e.0 == self.level { e } else { let r = self.home(rest); if r.0 > e.0 { r } else { e } };
        self.homes[s as usize] = (self.stamp, r.0, r.1);
        r
    }
    /// Are the variables of the set s bound at this level or above?
    fn in_scope(&self, mut s: u32, level: u32) -> bool {
        while s != 0 {
            let (v, rest) = self.cells[s as usize];
            if !self.env.get(&v).map_or(self.name.contains_key(&v), |e| e.0 <= level) { return false }
            s = rest;
        }
        true
    }
    fn meets(&self, mut s: u32, vs: &Set<V>) -> bool {
        while s != 0 { let (v, rest) = self.cells[s as usize]; if vs.contains(&v) { return true } s = rest }
        false
    }
    fn atom(&self, a: A) -> bool { matches!(self.o.n(a), AN::Var(_) | AN::Global(..) | AN::Univ(_) | AN::Nat(_) | AN::Dim(_) | AN::Hole | AN::Site(..)) }
    fn under<T>(&mut self, v: V, k: u32, f: impl FnOnce(&mut Self) -> T) -> T {
        self.level += 1; self.stamps += 1;
        // A variable that its scope doesn't name gets no name, so no stated type may name it.
        let named = match self.keys[k as usize].node { NONE => true, a => match self.o.n(a) { AN::Lam(_, b) | AN::Pi(_, _, _, b) | AN::Sigma(_, _, b) | AN::TLam(_, _, b) => self.uses_var(b, v), AN::Coe(_, l) => self.uses_var(self.list(l)[2], v), _ => true } };
        let (old, stamp) = (self.env.insert(v, (if named { self.level } else { u32::MAX }, k)), self.stamp);
        if old.is_some() || self.name.contains_key(&v) { self.again.insert(v); }
        self.stamp = self.stamps;
        let r = f(self);
        match old { Some(e) => { self.env.insert(v, e); } None => { self.env.remove(&v); } }
        self.level -= 1; self.stamp = stamp;
        r
    }
    fn walled<T>(&mut self, k: u32, f: impl FnOnce(&mut Self) -> T) -> T {
        self.level += 1;
        let old = std::mem::replace(&mut self.wall, (self.level, k));
        let r = f(self);
        self.wall = old; self.level -= 1;
        r
    }
    fn new_key(&mut self, node: A, home: u32, cand: bool, wall: bool) -> u32 {
        if self.keys.len() > 200_000_000 { crate::fail!("too-large", "the printer's graph") }
        self.keys.push(Key { node, home, kids: 0, n: 0, abs: 0.0, eff: 0.0, cand, bound: false, typed: false, wall, tight: wall, up: u32::MAX, deep: 0, states: 0 });
        self.keys.len() as u32 - 1
    }
    fn close(&mut self, k: u32, kids: &[u32]) -> u32 {
        let key = &mut self.keys[k as usize];
        key.kids = self.kids.len() as u32; key.n = kids.len() as u32;
        self.kids.extend_from_slice(kids);
        self.post.push(k);
        k
    }
    /// A scope of its own for a: nothing in it is bound outside.
    fn visit_wall(&mut self, a: A, lams: usize) -> u32 {
        let k = self.new_key(a, 0, false, true);
        let x = self.walled(k, |p| p.visit(a, lams > 0, lams));
        self.close(k, &[x])
    }
    /// May f, a function with its first arguments, be bound?
    fn partial(&self, f: A) -> bool {
        let f = self.marked(f).map_or(f, |m| m.1);
        let (mut h, mode) = (f, self.tune.2);
        if self.opts.readable {
            let (mut g, mut n) = (f, [0, 0]);
            loop { match self.o.n(g) { AN::App(x, _) => { n[1] += 1; g = x } AN::Named(x, ..) => { n[0] += 1; g = x } AN::Site(_, x) => g = x, _ => break } }
            if matches!(self.o.n(g), AN::Global(x, l) if crate::pretty::open_call(self.text(x), !self.text(l).is_empty(), n[0], n[1])) { return false }
        }
        if mode == 1 || !matches!(self.o.n(f), AN::App(..) | AN::Named(..)) { return true }
        if mode == 0 || mode == 3 && matches!(self.o.n(f), AN::App(..)) { return false }
        while let AN::App(g, x) | AN::Named(g, _, _, x) = self.o.n(h) { if matches!(self.o.n(self.marked(x).map_or(x, |m| m.1)), AN::Lam(..) | AN::TLam(..)) { return false } h = g }
        !matches!(self.o.n(h), AN::Global(g, _) if matches!(self.text(g), "◌≡◌" | "◌≡ᵖ◌" | "∀ᵖ" | "∃ᵖ"))
    }
    /// inline: it prints in place. lams: so many λs at its head are a pattern's.
    fn visit(&mut self, a: A, inline: bool, lams: usize) -> u32 {
        let (mark, a) = self.marked(a).map_or((None, a), |(t, e)| (Some(t), e));
        let n = self.o.n(a);
        if let AN::Unfold(k, e) = n { if self.unfolds[&k].is_empty() { return self.visit(e, inline, lams) } }
        if self.atom(a) { return a | ATOM }
        let i = self.info[&a];
        let (mut home, mut states) = (0, None);
        if self.share {
            let h = self.home(i.fv);
            home = if h.0 > self.wall.0 { h.1 } else { self.wall.1 };
            if !inline {
                if let Some(&k) = self.memo.get(&(a, home)) { return k }
                states = mark.filter(|&t| t != NONE && self.info[&t].flags & PINNED == 0 && self.in_scope(self.info[&t].fv, h.0.max(self.wall.0)));
                // A term that is checked only has its type at each place only if the type's variables mean the same there.
                if let (Some(t), 0) = (states, i.flags & INFER) { let fv = self.info[&t].fv; if self.meets(fv, &self.again) { states = None } else { self.leaned.push(fv) } }
            }
        }
        let cand = self.share && !inline && mark != Some(NONE) && (i.flags & TYPED != 0 || states.is_some()) && i.flags & PINNED == 0 && i.size >= if i.flags & INFER != 0 { self.tune.0 } else { 60 }
            && (!self.opts.loose || i.size >= match self.gives(a).0 { 'p' => 40, 'd' => 300, _ => 2000 })
            && (!self.calls || { let mut x = a; while let AN::Mark(_, y) = self.o.n(x) { x = y } matches!(self.o.n(x), AN::Raw(s, _) if self.text(s).ends_with(" at $;")) });
        let k = self.new_key(a, home, cand, false);
        if self.share && !inline { self.memo.insert((a, home), k); }
        if let (Some(t), true) = (states, cand) { self.keys[k as usize].states = self.visit(t, false, 0) }
        self.keys[k as usize].tight = inline || !matches!(n, AN::App(..) | AN::Named(..) | AN::Proj(..) | AN::Tuple(_) | AN::Record(..) | AN::Let(..) | AN::Elim(..) | AN::Coe(..));
        match n {
            AN::App(f, x) => { let at = matches!(self.o.n(x), AN::Var(v) if { let t = self.o.vars[v as usize].ty; t != NONE && self.is_dim(t) }); let f = self.visit(f, !at && !self.partial(f), 0); if f & ATOM == 0 { self.keys[f as usize].tight = true } let x = self.visit(x, false, 0); self.close(k, &[f, x]) }
            AN::Named(..) => {
                let (mut h, mut xs) = (a, vec![]);
                while let AN::App(f, x) | AN::Named(f, _, _, x) = self.o.n(h) { xs.push(x); h = f }
                let mut ks = vec![self.visit(h, true, 0)];
                for &x in xs.iter().rev() { ks.push(self.visit(x, false, 0)) }
                self.close(k, &ks)
            }
            AN::Lam(v, b) => {
                let b = self.under(v, k, |p| p.visit(b, lams > 1, lams.saturating_sub(1)));
                self.close(k, &[b])
            }
            AN::Pi(_, v, t, b) | AN::Sigma(v, t, b) | AN::TLam(v, t, b) => { let t = self.visit(t, false, 0); let b = self.under(v, k, |p| p.visit(b, false, 0)); self.close(k, &[t, b]) }
            AN::Let(_, t, e, b) if self.instance(t) => { let e = self.visit(e, true, 0); let b = self.walled(k, |p| p.visit(b, false, 0)); self.close(k, &[e, b]) }
            AN::Let(v, t, e, b) => {
                let t = if self.typed(t) { Some(self.visit(t, false, 0)) } else { None };
                let e = self.visit(e, false, 0);
                let b = self.under(v, k, |p| p.visit(b, false, 0));
                match t { Some(t) => self.close(k, &[e, b, t]), None => self.close(k, &[e, b]) }
            }
            AN::Ann(t, e) => { let t = self.visit(t, false, 0); let e = self.visit(e, false, 0); self.close(k, &[t, e]) }
            AN::Proj(x, _) => { let x = self.visit(x, false, 0); self.close(k, &[x]) }
            AN::Mark(_, x) => { let x = self.visit(x, true, 0); self.close(k, &[x]) }
            AN::Record(_, xs) | AN::Tuple(xs) => { let ks: Vec<u32> = self.list(xs).iter().map(|&x| self.visit(x, false, 0)).collect(); self.close(k, &ks) }
            AN::Coe(v, l) => {
                let l = self.list(l);
                let (r, s) = (self.visit(l[0], false, 0), self.visit(l[1], false, 0));
                let t = self.under(v, k, |p| p.visit(l[2], false, 0));
                let x = self.visit(l[3], false, 0);
                self.close(k, &[r, s, t, x])
            }
            AN::Unfold(_, e) | AN::Inst(_, e) => { let e = self.walled(k, |p| p.visit(e, false, 0)); self.close(k, &[e]) }
            AN::Elim(x, ms, cs) => {
                let mut ks = vec![self.visit(x, false, 0)];
                for &m in self.list(ms) { ks.push(self.visit(m, false, 0)) }
                for &c in self.list(cs) { ks.push(self.visit(c, true, 0)) }
                self.close(k, &ks)
            }
            AN::Case(_, sh, b) => { let n = self.text(sh).len(); let b = self.visit(b, n > 0, n); self.close(k, &[b]) }
            AN::Raw(t, xs) => {
                let (t, xs, mut ks, mut face) = (self.text(t), self.list(xs), vec![], false);
                for (at, c) in t.char_indices() {
                    if c == '↦' { face = true }
                    if c != '$' { continue }
                    let (x, dots) = (xs[ks.len()], t[at + 1..].bytes().take_while(|&b| b == b'.').count());
                    ks.push(if (face || t.starts_with("cunfold ")) && !self.atom(x) { self.visit_wall(x, dots) } else { self.visit(x, dots > 0 || t[at + 1..].starts_with([',', ';', ':']), dots) })
                }
                self.close(k, &ks)
            }
            _ => unreachable!(),
        }
    }
    fn kids_of(&self, k: u32) -> std::ops::Range<usize> { let k = &self.keys[k as usize]; k.kids as usize..(k.kids + k.n) as usize }
    fn kid(&self, k: u32, i: usize) -> u32 { self.kids[self.keys[k as usize].kids as usize + i] }
    /// Decides what is bound, parents before children.
    fn decide(&mut self) {
        let mut total = 0.0;
        self.keys[0].abs = 1.0;
        for j in (0..self.post.len()).rev() {
            let k = self.post[j];
            let key = self.keys[k as usize];
            let mut eff = key.abs;
            let (mut bound, mut typed) = (false, key.typed);
            if key.cand && key.abs > 0.0 {
                let h = self.keys[key.home as usize].eff;
                let (m, size) = (key.abs / h, self.info[&key.node].size as f64);
                if m > 1.5 && (m - 1.0) * size > self.tune.1 + 4.0 * m { bound = true; typed = true; eff = h }
            }
            let mut up = key.up;
            if bound && self.opts.sink {
                while up != key.home && (self.keys[up as usize].tight || self.keys[up as usize].eff > eff * 1.2) { up = self.keys[up as usize].up }
            } else if bound { up = key.home }
            let deep = if up == u32::MAX { 0 } else { self.keys[up as usize].deep + 1 };
            let kk = &mut self.keys[k as usize];
            kk.eff = eff; kk.bound = bound; kk.typed = typed; kk.up = up; kk.deep = deep;
            total += eff * (4 + 4 * key.n) as f64;
            if bound && key.states != 0 && key.states & ATOM == 0 { self.keys[key.states as usize].abs += eff }
            let n = if key.wall { AN::Hole } else { self.o.n(key.node) };
            for (i, x) in self.kids_of(k).enumerate() {
                let x = self.kids[x];
                if x & ATOM != 0 { continue }
                match n {
                    AN::Lam(..) if i == 1 && !typed => continue,
                    AN::Ann(..) if i == 0 && !typed && self.o.is_optional(key.node) => continue,
                    AN::Lam(..) if i == 0 && typed => self.keys[x as usize].typed = true,
                    AN::Let(..) if i == 1 && typed => self.keys[x as usize].typed = true,
                    _ => {}
                }
                self.keys[x as usize].abs += eff;
                if self.opts.sink && eff > 0.0 {
                    let (mut a, mut b) = (self.keys[x as usize].up, k);
                    if a == u32::MAX { a = b }
                    while a != b { if self.keys[a as usize].deep > self.keys[b as usize].deep { a = self.keys[a as usize].up } else { b = self.keys[b as usize].up } }
                    self.keys[x as usize].up = a;
                }
            }
        }
        if total > self.opts.limit { crate::fail!("too-large", "the text has some {total:.0} characters") }
        for &k in &self.post { let key = &self.keys[k as usize]; if key.bound { self.lets.entry(if key.up == key.home { key.home } else { key.up | ATOM }).or_default().push(k) } }
    }

    // Names
    fn free(&self, s: &str) -> bool { !self.live.contains_key(s) && !self.globals.contains(s) && !self.more.contains(s) }
    fn take(&mut self, base: Rc<str>, s: Rc<str>) -> Rc<str> {
        *self.live.entry(s.clone()).or_insert(0) += 1;
        *self.count.entry(base.clone()).or_insert(0) += 1;
        self.trail.push((base, s.clone()));
        s
    }
    fn fresh(&mut self, base: Rc<str>, numbered: bool) -> Rc<str> {
        if !numbered && self.free(&base) { return self.take(base.clone(), base) }
        let mut n = self.count.get(&base).copied().unwrap_or(0) + numbered as u32;
        loop {
            let s = crate::names::again(&base, n.max(1) as usize, numbered);
            if self.free(&s) && !crate::names::is_global(&s) { return self.take(base, s.into()) }
            n += 1;
        }
    }
    fn fresh_var(&mut self, v: V) -> Rc<str> {
        let h = self.o.vars[v as usize].hint;
        let base = match self.base.get(&h) { Some(b) => b.clone(), None => { let b: Rc<str> = crate::names::binder(self.text(h)).into(); self.base.insert(h, b.clone()); b } };
        self.fresh(base, false)
    }
    /// A readable binder may hide a variable that its body does not name. beside: the names of its own λ.
    fn fresh_over(&mut self, v: V, b: A, beside: &[Rc<str>]) -> Rc<str> {
        if !self.opts.readable { return self.fresh_var(v) }
        let h = self.o.vars[v as usize].hint;
        let base = match self.base.get(&h) { Some(b) => b.clone(), None => { let b: Rc<str> = crate::names::binder(self.text(h)).into(); self.base.insert(h, b.clone()); b } };
        if !self.live.contains_key(&base) || self.globals.contains(&*base) || self.more.contains(&*base) || beside.contains(&base) || self.levels.iter().any(|l| *l.1 == *base) || self.lettexts.contains(&base) { return self.fresh(base, false) }
        let mut s = self.info[&b].fv;
        while s != 0 { let (w, r) = self.cells[s as usize]; if w != v && self.name.get(&w) == Some(&base) { return self.fresh(base, false) } s = r }
        self.take(base.clone(), base)
    }
    fn release(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let (b, s) = self.trail.pop().unwrap();
            *self.count.get_mut(&b).unwrap() -= 1;
            let c = self.live.get_mut(&s).unwrap(); *c -= 1;
            if *c == 0 { self.live.remove(&s); }
        }
    }
    fn set(&mut self, v: V, s: Rc<str>) -> (V, Option<Rc<str>>) { (v, self.name.insert(v, s)) }
    fn unset(&mut self, old: Vec<(V, Option<Rc<str>>)>) { for (v, s) in old.into_iter().rev() { match s { Some(s) => { self.name.insert(v, s); } None => { self.name.remove(&v); } } } }
    /// A name that callers write: it stands as it is.
    fn fixed(&mut self, s: &str) -> Rc<str> {
        if self.globals.contains(s) || self.more.contains(s) {
            match crate::names::path(s) { Some(p) if !self.inside.contains(s) => { self.hidden.insert(s.into(), p); } _ => crate::fail!("name-clash", "the binder {s} hides a global") }
        }
        let s: Rc<str> = s.into();
        self.take(s.clone(), s)
    }

    // Text
    fn put(&mut self, s: &str) { self.s.push_str(s) }
    fn newline(&mut self) { while self.s.ends_with(' ') { self.s.pop(); } self.s.push('\n'); self.line = self.s.len(); for _ in 0..self.indent { self.s.push(' ') } }
    fn gap(&mut self) { if self.s.len() - self.line > WIDTH { self.newline() } else { self.s.push(' ') } }
    fn paren(&mut self, on: bool, f: impl FnOnce(&mut Self)) { if on { self.s.push('(') } f(self); if on { self.s.push(')') } }
    fn global(&mut self, g: Sym) { let g = self.text(g); if !self.uses.contains(g) { self.uses.insert(g.into()); } self.put_global(g) }
    fn put_global(&mut self, g: &str) { match self.hidden.get(g) { Some(p) => self.s.push_str(p), None => self.s.push_str(g) } }
    fn put_level(&mut self, l: &str) {
        if self.levels.is_empty() || !l.contains('ℓ') { return self.put(l) }
        for w in l.split_inclusive([' ', ',', '(', ')', '{', '}']) {
            let k = w.trim_end_matches([' ', ',', '(', ')', '{', '}']);
            match self.levels.iter().find(|p| p.0 == k) { Some(p) => { self.s.push_str(&p.1); self.s.push_str(&w[k.len()..]) } None => self.s.push_str(w) }
        }
    }
    fn node(&self, k: u32) -> AN { if k & ATOM != 0 { self.o.n(k & !ATOM) } else { self.o.n(self.keys[k as usize].node) } }
    fn named(&self, k: u32) -> bool { k & ATOM == 0 && self.keys[k as usize].bound }
    fn plain(&self, k: u32) -> bool { k & ATOM == 0 && !self.keys[k as usize].bound && !self.keys[k as usize].wall }
    fn has_lets(&self, k: u32) -> bool { self.lets.contains_key(&k) }
    fn uses_var(&self, b: A, v: V) -> bool { self.has(self.info[&b].fv, v) }

    fn root(&mut self, a: A, prec: Prec, tree: u32) { self.rooted(a, tree, 0); self.term(0, prec) }
    /// lams: so many λs at the head are a pattern's.
    fn rooted(&mut self, a: A, tree: u32, lams: usize) {
        let size = self.info(a).size;
        self.share = size > tree || self.opts.readable;
        self.calls = size <= tree;
        // A text of this length isn't read, so it may as well be short.
        self.tune = if self.opts.readable && size > 12_000 { (12, 14.0, 3) } else { (self.opts.share, self.opts.cost, self.opts.partial) };
        self.homes.resize(self.cells.len(), (u32::MAX, 0, 0));
        loop {
            self.keys.clear(); self.kids.clear(); self.post.clear(); self.memo.clear(); self.lets.clear(); self.letname.clear(); self.leaned.clear();
            self.stamps += 1; self.stamp = self.stamps; self.level = 0; self.wall = (0, 0);
            let k = self.new_key(a, 0, false, true);
            let x = self.visit(a, lams > 0, lams);
            self.close(k, &[x]);
            if !self.leaned.iter().any(|&s| self.meets(s, &self.again)) { break }
        }
        self.decide();
    }
    /// What kind of term a is (see pretty::gives), and a name for it.
    fn gives(&self, mut a: A) -> (char, String) {
        let word = |s: &str| { let w = s.rsplit('-').next().unwrap().trim_end_matches(['\'', 'ᵖ', 'ᶜ']); if w.len() > 1 && w.len() < 16 && w.bytes().all(|b| b.is_ascii_alphabetic() || b == b'_') { crate::names::snake(w) } else { "s".into() } };
        loop {
            match self.o.n(a) {
                AN::App(f, _) | AN::Named(f, ..) | AN::Site(_, f) | AN::Mark(_, f) | AN::Let(_, _, _, f) | AN::TLam(_, _, f) | AN::Lam(_, f) | AN::Inst(_, f) | AN::Unfold(_, f) | AN::Ann(_, f) => a = f,
                AN::Global(g, _) => { let k = crate::pretty::gives(self.text(g)); return (k, if k == 'p' { "h".into() } else { word(self.text(g)) }) }
                AN::Proj(x, l) => { let (k, l) = (self.gives(x).0, self.text(l)); return if k == 'p' { ('p', "h".into()) } else if l.starts_with("to_") || l == "coded" || l == "carrier" { ('t', word(l)) } else { ('d', word(l)) } }
                AN::Var(v) => return if self.text(self.o.vars[v as usize].hint).starts_with('h') { ('p', "h".into()) } else { ('d', "s".into()) },
                AN::Pi(..) | AN::Sigma(..) | AN::Univ(_) => return ('t', "T".into()),
                AN::Raw(..) | AN::Coe(..) => return ('p', "h".into()),
                _ => return ('d', "s".into()),
            }
        }
    }
    /// A chain of keys. Each has a binder's type and the next key, and the last has the result r and the proof b.
    fn visit_both(&mut self, bs: &[(V, A)], r: A, b: A) -> u32 {
        let k = self.new_key(NONE, 0, false, true);
        let Some((&(v, t), rest)) = bs.split_first() else { let (r, b) = (self.visit(r, false, 0), self.visit(b, false, 0)); return self.close(k, &[r, b]) };
        let t = self.visit(t, false, 0);
        let x = self.under(v, k, |p| p.visit_both(rest, r, b));
        self.close(k, &[t, x])
    }
    fn decide_both(&mut self, bs: &[(V, A)], r: A, b: A) -> u32 {
        (self.share, self.calls, self.tune) = (true, false, (self.opts.share, self.opts.cost, self.opts.partial));
        self.homes.resize(self.cells.len(), (u32::MAX, 0, 0));
        let first = loop {
            self.keys.clear(); self.kids.clear(); self.post.clear(); self.memo.clear(); self.lets.clear(); self.letname.clear(); self.leaned.clear();
            self.stamps += 1; self.stamp = self.stamps; self.level = 0; self.wall = (0, 0);
            let k = self.new_key(NONE, 0, false, true);
            let x = self.visit_both(bs, r, b);
            self.close(k, &[x]);
            if !self.leaned.iter().any(|&s| self.meets(s, &self.again)) { break x }
        };
        self.decide();
        first
    }
    /// Prints a theorem so that its statement and proof begin with the same binders and lets, which antt's kernel then reads and types once.
    fn both(&mut self, s: &Slot, b: A, own: &[String], e: &mut Emitted) {
        let from = s.binders.iter().rposition(|b| b.mode != Mode::Explicit).map_or(0, |k| k + 1);
        let (bs, r, b) = chain_of(self.o, &s.binders[from..], s.result, b);
        let head = Slot { binders: s.binders[..from].to_vec(), ..s.clone() };
        self.sig_head(&head);
        let first = self.decide_both(&bs, r, b);
        let mut chain = vec![first];
        for _ in &bs { chain.push(self.kid(*chain.last().unwrap(), 1)) }
        let (mut stated, mut todo): (Set<u32>, Vec<u32>) = (Set::default(), chain.iter().map(|&k| self.kid(k, 0)).collect());
        while let Some(k) = todo.pop() {
            if k & ATOM != 0 || !stated.insert(k) { continue }
            let key = self.keys[k as usize];
            let skip = (!key.typed && self.o.is_optional(key.node)) as usize;
            todo.extend(self.kids_of(k).skip(skip).map(|i| self.kids[i]));
            if key.bound && key.states != 0 { todo.push(key.states) }
        }
        // The lets that only the proof needs come after all binders.
        let (homes, mut late): (Vec<u32>, Vec<u32>) = ([0].into_iter().chain(chain[..bs.len()].iter().copied()).collect(), vec![]);
        for h in &homes { if let Some(l) = self.lets.get_mut(h) { late.extend(l.iter().filter(|k| !stated.contains(k))); l.retain(|k| stated.contains(k)); if l.is_empty() { self.lets.remove(h); } } }
        let names: Vec<Rc<str>> = bs.iter().map(|x| if x.0 == 0 { "_".into() } else { self.fresh_var(x.0) }).collect();
        for proof in [false, true] {
            let (mark, mut old) = (self.trail.len(), vec![]);
            if proof { self.indent = 2; self.put(&lhs_of(&head)); self.put(" = ") }
            self.put_lets(0);
            for (k, x) in bs.iter().enumerate() {
                if proof { self.put("λ "); self.put(&names[k]); self.put(".") } else { self.put("("); self.put(&names[k]); self.put(" : "); self.term(self.kid(chain[k], 0), TOP); self.put(") →") }
                self.gap();
                old.push(self.set(x.0, names[k].clone()));
                self.put_lets(chain[k]);
            }
            let last = chain[bs.len()];
            if proof && !late.is_empty() { self.lets.insert(last, std::mem::take(&mut late)); self.put_lets(last) }
            self.term(self.kid(last, proof as usize), TOP);
            self.unset(old); self.release(mark);
            if proof { e.term = self.take_text(); e.term_uses = self.take_uses(own) } else { e.sig = self.take_text(); e.uses = self.take_uses(own) }
        }
    }
    /// A theorem's signature up to the end of its binders.
    fn sig_head(&mut self, s: &Slot) {
        let levels: Vec<String> = s.levels.iter().map(|l| self.levels.iter().find(|p| p.0 == *l).map_or(l, |p| &p.1).clone()).collect();
        for l in &levels { let l: Rc<str> = l.as_str().into(); self.take(l.clone(), l); }
        self.indent = 4;
        self.put(marks_of(s)); self.put("pub "); self.put(&s.name);
        if !levels.is_empty() { self.put(" {"); self.put(&levels.join(" ")); self.put("}") }
        self.put(" : ");
        if !s.binders.is_empty() { self.binders(&written(s)); self.put(" →"); self.gap() }
    }
    /// The lets of a scope. Their names stay until the caller releases them.
    fn put_lets(&mut self, k: u32) {
        let Some(n) = self.lets.get(&k).map(|l| l.len()) else { return };
        for i in 0..n {
            let l = self.lets[&k][i];
            let base: Rc<str> = if self.opts.readable { self.gives(self.keys[l as usize].node).1.into() } else { "s".into() };
            if self.s.len() - self.line > self.indent && !self.s.ends_with('(') { self.newline() }
            let s = self.fresh(base, true);
            self.put("let "); self.put(&s);
            if let AN::Ann(..) = self.node(l) { self.put(" : "); self.term(self.kid(l, 0), TOP); self.put(" = "); self.term(self.kid(l, 1), TOP) } else {
                let t = self.keys[l as usize].states;
                if t != 0 { self.put(" : "); self.term(t, TOP) }
                self.put(" = "); self.open(l, TOP)
            }
            self.put(" in");
            self.lettexts.insert(s.clone());
            self.letname.insert(l, s);
            if self.s.len() as f64 > 4.0 * self.opts.limit { crate::fail!("too-large", "the text has over {} bytes", self.s.len()) }
        }
        self.newline();
    }
    /// The body of a binder k, behind the lets that stand there.
    fn body(&mut self, k: u32, b: u32, prec: Prec) {
        if !self.has_lets(k) { return self.term(b, prec) }
        let mark = self.trail.len();
        self.paren(prec > TOP, |p| { p.put_lets(k); p.term(b, TOP) });
        self.release(mark)
    }
    fn term(&mut self, k: u32, prec: Prec) {
        if k & ATOM != 0 { return self.put_atom(k & !ATOM, prec) }
        if self.keys[k as usize].bound { let s = self.letname[&k].clone(); return self.put(&s) }
        self.open(k, prec)
    }
    fn put_atom(&mut self, a: A, prec: Prec) {
        match self.o.n(a) {
            AN::Var(v) => { let Some(s) = self.name.get(&v).cloned() else { crate::fail!("unbound", "the variable {} is not bound", self.text(self.o.vars[v as usize].hint)) }; self.put(&s) }
            AN::Global(g, l) => { let l = self.text(l); if l.is_empty() || self.inside.contains(self.text(g)) { self.global(g) } else { self.paren(prec > APP, |p| { p.global(g); p.put(" {"); p.put_level(l); p.put("}") }) } }
            AN::Univ(l) => { let l = self.text(l); self.paren(prec > APP, |p| { p.put("Type "); p.paren(l.contains(' '), |p| p.put_level(l)) }) }
            AN::Nat(n) => { write!(self.s, "{}", self.o.nats[n as usize].to_string()).unwrap() }
            AN::Dim(d) => self.put(if d == 0 { "0" } else { "1" }),
            AN::Hole => self.put("?h"),
            AN::Site(_, x) => {
                let par = prec > APP && matches!(self.o.n(x), AN::Global(_, l) if !self.text(l).is_empty());
                self.paren(par, |p| p.put_atom(x, TOP))
            }
            _ => unreachable!(),
        }
    }
    /// n λs from k on: their names, then the lets and the body. pattern writes the names.
    fn lams(&mut self, k: u32, n: usize, pattern: impl FnOnce(&mut Self, &[Rc<str>])) { self.patterns(k, n, 0, pattern) }
    fn is_split(&self, k: u32) -> bool { self.plain(k) && matches!(self.node(k), AN::Raw(t, _) if self.text(t)[1..].starts_with("split ")) }
    /// let (a, b) = h in body
    fn split(&mut self, k: u32, prec: Prec) {
        let (h, f) = (self.kid(k, 0), self.kid(k, 1));
        let (AN::Lam(a, r), AN::Lam(b, body)) = (self.node(f), self.node(self.kid(f, 0))) else { crate::fail!("print", "a pattern lacks its λ") };
        let (ua, ub) = (a != b && self.uses_var(r, a), self.uses_var(body, b));
        let mut x = h;
        while self.plain(x) && matches!(self.node(x), AN::Proj(..)) { x = self.kid(x, 0) }
        let lets = self.has_lets(f) || self.has_lets(self.kid(f, 0));
        if !(ua && ub) && !lets && (!ua && !ub || matches!(self.node(x), AN::Var(_))) {
            let mut old = vec![];
            if ua || ub {
                let (s, line) = (std::mem::take(&mut self.s), std::mem::take(&mut self.line));
                self.term(h, ARG);
                let path = std::mem::replace(&mut self.s, s) + if ua { ".0" } else { ".1" };
                self.line = line;
                old.push(self.set(if ua { a } else { b }, path.into()));
            }
            self.term(self.kid(self.kid(f, 0), 0), prec);
            return self.unset(old);
        }
        self.paren(prec > TOP, |p| p.patterns(f, 2, 1, |p, xs| {
            if p.share && p.s.len() - p.line > p.indent && !p.s.ends_with('(') { p.newline() }
            p.put("let ("); p.put(&xs.join(", ")); p.put(") = "); p.term(h, TOP); p.put(" in"); p.gap()
        }))
    }
    /// tuples: 1, a variable that is only taken apart is a pattern; 2, and further λs join.
    fn patterns(&mut self, mut k: u32, n: usize, tuples: u8, pattern: impl FnOnce(&mut Self, &[Rc<str>])) {
        let (mark, mut ks, mut names, beside): (_, _, Vec<Rc<str>>, _) = (self.trail.len(), vec![], vec![], std::mem::take(&mut self.beside));
        if k & ATOM == 0 && self.keys[k as usize].wall {
            assert!(!self.has_lets(k) || n > 0);
            ks.push((k, None));
            k = self.kid(k, 0);
        }
        for _ in 0..n {
            let AN::Lam(v, b) = self.node(k) else { crate::fail!("print", "a pattern lacks its λ") };
            let s = if self.uses_var(b, v) { self.fresh_over(v, b, &[&names[..], &beside[..]].concat()) } else { "_".into() };
            names.push(s.clone()); ks.push((k, Some((v, s))));
            k = self.kid(k, 0);
        }
        while tuples > 0 {
            let next = |p: &mut Self, k: u32| { let AN::Lam(v, b) = p.node(k) else { unreachable!() }; let s: Rc<str> = if p.uses_var(b, v) { p.fresh_var(v) } else { "_".into() }; (s.clone(), (k, Some((v, s)))) };
            if tuples > 1 && self.plain(k) && !self.keys[k as usize].typed && matches!(self.node(k), AN::Lam(..)) { let (s, e) = next(self, k); names.push(s); ks.push(e); k = self.kid(k, 0); continue }
            if !self.is_split(k) { break }
            let (AN::Var(w), f) = (self.node(self.kid(k, 0)), self.kid(k, 1)) else { break };
            let Some(old) = ks.iter().rev().find_map(|e| e.1.as_ref().filter(|x| x.0 == w)).map(|x| x.1.clone()) else { break };
            if self.uses_var(self.keys[f as usize].node, w) { break }
            let (a, e) = next(self, f);
            ks.push(e);
            let (b, e) = next(self, self.kid(f, 0));
            ks.push(e);
            let tuple = format!("({a}, {b})");
            for x in &mut names {
                let at = x.match_indices(&*old).find(|m| x[..m.0].chars().last().is_none_or(|c| "( ".contains(c)) && x[m.0 + old.len()..].chars().next().is_none_or(|c| "),".contains(c))).map(|m| m.0);
                if let Some(i) = at { *x = format!("{}{tuple}{}", &x[..i], &x[i + old.len()..]).into(); break }
            }
            k = self.kid(self.kid(f, 0), 0);
        }
        pattern(self, &names);
        let mut old = vec![];
        for (j, x) in ks { if let Some((v, s)) = x { old.push(self.set(v, s)) } self.put_lets(j) }
        self.term(k, TOP);
        self.unset(old); self.release(mark)
    }
    fn brackets(m: Mode) -> (&'static str, &'static str) { match m { Mode::Explicit => ("(", ")"), Mode::Implicit => ("{", "}"), Mode::Inst => ("⦃", "⦄") } }
    fn open(&mut self, k: u32, prec: Prec) {
        let key = self.keys[k as usize];
        let end = std::mem::take(&mut self.end);
        if key.wall { let x = self.kid(k, 0); return self.body(k, x, prec) }
        if !key.tight && self.has_lets(k | ATOM) {
            let mark = self.trail.len();
            self.paren(prec > TOP, |p| { p.put_lets(k | ATOM); p.bare(k, TOP, false) });
            return self.release(mark);
        }
        self.bare(k, prec, end)
    }
    fn bare(&mut self, k: u32, prec: Prec, end: bool) {
        let key = self.keys[k as usize];
        match self.o.n(key.node) {
            AN::App(..) => {
                let (mut h, mut xs) = (k, vec![]);
                loop {
                    xs.push(self.kid(h, 1));
                    h = self.kid(h, 0);
                    if !self.plain(h) || !matches!(self.node(h), AN::App(..)) { break }
                }
                xs.reverse();
                if let Some(ms) = match self.node(h) { AN::Global(g, _) if h & ATOM != 0 => crate::rec::modes(self.text(g)), _ => None } {
                    return self.paren(prec > APP, |p| { p.head(h); for (i, &x) in xs.iter().enumerate() { p.gap(); match ms.get(i) { Some((m, n)) if *m != Mode::Explicit => { let (l, r) = Self::brackets(*m); p.put(l); p.put(n); p.put(" = "); p.term(x, TOP); p.put(r) } _ => p.term(x, ARG) } } });
                }
                if self.opts.readable && self.operator(h, &xs, prec, end) { return }
                let last = self.trailing(*xs.last().unwrap(), if end { TOP } else { prec });
                self.paren(prec > APP, |p| { p.head(h); for (i, &x) in xs.iter().enumerate() { p.gap(); p.term(x, if last && i + 1 == xs.len() { TOP } else { ARG }) } })
            }
            AN::Inst(v, _) => self.paren(prec > TOP, |p| {
                let (mark, x) = (p.trail.len(), p.name[&v].clone());
                let s = if x.chars().count() > 3 { let b = ["i", "j", "k", "l"].into_iter().find(|b| p.free(b)).unwrap_or("i"); p.fresh(b.into(), false) } else { p.fresh(format!("{}'", x.trim_matches(['«', '»'])).into(), false) };
                p.put("let instance "); p.put(&s); p.put(" = "); p.put(&x); p.put(" in"); p.gap();
                p.body(k, p.kid(k, 0), TOP);
                p.release(mark)
            }),
            AN::Mark(..) => self.term(self.kid(k, 0), prec),
            AN::TLam(..) => self.paren(prec > TOP, |p| {
                let (mark, mut old, mut j) = (p.trail.len(), vec![], k);
                p.put("λ");
                let mut all: Vec<Rc<str>> = vec![];
                loop {
                    let (first, AN::TLam(v, t, b)) = (j, p.node(j)) else { unreachable!() };
                    let mut group = vec![(v, b)];
                    while p.opts.readable && !p.has_lets(j) && p.plain(p.kid(j, 1)) {
                        match p.node(p.kid(j, 1)) { AN::TLam(w, u, c) if u == t && !group.iter().any(|g| p.uses_var(t, g.0)) => { group.push((w, c)); j = p.kid(j, 1) } _ => break }
                    }
                    let mut names: Vec<Rc<str>> = vec![];
                    for (i, &(v, c)) in group.iter().enumerate() { let s = if p.uses_var(c, v) && !group[i + 1..].iter().any(|g| g.0 == v) { p.fresh_over(v, b, &all) } else { "_".into() }; all.push(s.clone()); names.push(s) }
                    p.put(" ("); p.put(&names.join(" ")); p.put(" : "); p.term(p.kid(first, 0), TOP); p.put(")");
                    for (g, s) in group.iter().zip(names) { old.push(p.set(g.0, s)) }
                    let x = p.kid(j, 1);
                    if p.has_lets(j) || !p.plain(x) || !matches!(p.node(x), AN::TLam(..)) { break }
                    j = x;
                }
                let x = p.kid(j, 1);
                if !p.has_lets(j) && p.plain(x) && !p.keys[x as usize].typed && matches!(p.node(x), AN::Lam(..)) { p.beside = all; p.patterns(x, 1, 2, |p, xs| { for x in xs { p.put(" "); p.put(x) } p.put(". ") }) }
                else { p.put(". "); p.body(j, x, TOP) }
                p.unset(old); p.release(mark)
            }),
            AN::Named(..) => {
                let (mut h, mut ms) = (key.node, vec![]);
                loop { match self.o.n(h) { AN::App(f, _) => { ms.push(None); h = f } AN::Named(f, m, l, _) => { ms.push(Some((m, l))); h = f } _ => break } }
                ms.reverse();
                if matches!(self.o.n(h), AN::Global(g, _) if plain(self.text(g))) { ms.fill(None) }
                let order = match self.o.n(match self.o.n(h) { AN::Site(_, g) => g, _ => h }) { AN::Global(g, _) if plain(self.text(g)) => None, AN::Global(g, _) => crate::sig::order(self.text(g), ms.iter().map(|m| m.map(|m| self.text(m.1)))), _ => None };
                self.paren(prec > APP, |p| {
                    p.head(p.kid(k, 0));
                    for i in 0..ms.len() {
                        let i = order.as_ref().map_or(i, |o| o[i]);
                        let (m, x) = (&ms[i], p.kid(k, i + 1));
                        p.gap();
                        match *m { None => p.term(x, if i + 1 == ms.len() && p.trailing(x, if end { TOP } else { prec }) { TOP } else { ARG }), Some((m, l)) => { let (a, b) = Self::brackets(m); p.put(a); p.put(p.text(l)); p.put(" = "); p.term(x, TOP); p.put(b) } }
                    }
                })
            }
            AN::Lam(..) if self.opts.readable && self.section(k) => {}
            AN::Lam(..) => {
                let (mut n, mut j) = (1, self.kid(k, 0));
                while self.plain(j) && !self.keys[j as usize].typed && matches!(self.node(j), AN::Lam(..)) { n += 1; j = self.kid(j, 0) }
                self.paren(prec > TOP, |p| p.patterns(k, n, 2, |p, xs| { p.put("λ"); for x in xs { p.put(" "); p.put(x) } p.put(". ") }))
            }
            AN::Pi(m, v, _, b) => self.paren(prec > ARROW, |p| {
                if m != Mode::Explicit { crate::fail!("print", "an inner binder in braces") }
                p.binder(k, v, b, " →", if p.opts.readable { ARROW } else { TIMES }, TOP)
            }),
            AN::Sigma(v, _, b) => self.paren(prec > if self.opts.readable && self.uses_var(b, v) { ARROW } else { TIMES }, |p| if p.opts.readable { p.binder(k, v, b, " ×", TIMES, TIMES + 1) } else { p.binder(k, v, b, " ×", APP, APP) }),
            AN::Let(v, t, ..) => self.paren(prec > TOP, |p| {
                let mark = p.trail.len();
                let s = p.fresh_var(v);
                if p.share && p.s.len() - p.line > p.indent && !p.s.ends_with('(') { p.newline() }
                p.put(if p.instance(t) { "let instance " } else { "let " }); p.put(&s);
                if p.typed(t) { p.put(" : "); p.term(p.kid(k, 2), TOP) }
                p.put(" = "); p.term(p.kid(k, 0), TOP); p.put(" in"); p.gap();
                let old = vec![p.set(v, s)];
                p.body(k, p.kid(k, 1), TOP);
                p.unset(old); p.release(mark)
            }),
            AN::Ann(..) if !key.typed && self.o.is_optional(key.node) => self.term(self.kid(k, 1), prec),
            AN::Ann(..) => self.paren(prec > TOP, |p| {
                let mark = p.trail.len();
                let s = p.fresh("a".into(), false);
                p.put("let "); p.put(&s); p.put(" : "); p.term(p.kid(k, 0), TOP); p.put(" = "); p.term(p.kid(k, 1), TOP); p.put(" in "); p.put(&s);
                p.release(mark)
            }),
            AN::Proj(_, l) => {
                let mut x = self.kid(k, 0);
                while self.opts.readable && self.plain(x) && matches!(self.node(x), AN::Proj(_, p) if crate::rec::passes(self.text(p))) { x = self.kid(x, 0) }
                let bare = self.named(x) || matches!(self.node(x), AN::Var(_) | AN::Proj(..)) || matches!(self.node(x), AN::Global(g, l) if self.text(l).is_empty() && (self.opts.readable || "𝐄𝐍𝐂𝐕𝐋𝐎𝐅𝐆𝐐𝐏".contains(self.text(g))));
                self.paren(!bare, |p| p.term(x, TOP));
                self.put("."); self.put(self.text(l))
            }
            AN::Record(ls, _) if self.list(ls).first().is_none_or(|&l| self.text(l) != "0") => self.paren(prec > APP, |p| {
                let from = p.list(ls).first().is_some_and(|&l| p.text(l) == "\u{1}") as usize;
                p.put("record ");
                if from == 1 { let x = p.kid(k, 0); p.paren(!p.named(x) && !matches!(p.node(x), AN::Var(_)), |p| p.term(x, TOP)); p.put(" ") }
                p.put("{");
                for (i, &l) in p.list(ls).iter().enumerate().skip(from) { if i > from { p.put(";") } p.gap(); p.put(p.text(l)); p.put(" = "); p.term(p.kid(k, i), TOP) }
                p.put(if key.n == 0 { "}" } else { " }" })
            }),
            AN::Tuple(_) | AN::Record(..) => { self.put("("); for i in 0..key.n as usize { if i > 0 { self.put(","); self.gap() } self.term(self.kid(k, i), TOP) } self.put(")") }
            AN::Coe(v, l) => self.paren(prec > APP, |p| {
                p.put("coe "); p.term(p.kid(k, 0), ARG); p.put(" "); p.term(p.kid(k, 1), ARG); p.put(" (");
                let mark = p.trail.len();
                let s = if p.uses_var(p.list(l)[2], v) { p.fresh_var(v) } else { "_".into() };
                p.put(&s); p.put(". ");
                let old = vec![p.set(v, s)];
                p.body(k, p.kid(k, 2), TOP);
                p.unset(old); p.release(mark);
                p.put(")"); p.gap(); p.term(p.kid(k, 3), ARG + 1)
            }),
            AN::Unfold(u, _) => self.paren(prec > TOP, |p| {
                p.put("unfold");
                for x in p.unfolds[&u].clone().iter() { p.gap(); p.put_global(x); p.uses.insert(x.clone()); }
                p.put(" in"); p.gap();
                p.body(k, p.kid(k, 0), TOP)
            }),
            AN::Elim(_, ms, _) => self.paren(prec > TOP, |p| {
                let m = p.list(ms).len();
                if matches!(p.node(p.kid(k, 0)), AN::Global(g, _) if p.text(g) == crate::wf::FUNCTION) {
                    p.put("elim");
                    for &c in p.list(ms) { if let AN::Global(g, _) = p.o.n(c) { p.uses.insert(p.text(g)[1..].into()); } }
                } else {
                    p.put("elim "); p.term(p.kid(k, 0), ARG + 1);
                    if m > 0 { p.put(" as") }
                    for i in 1..=m { p.gap(); p.term(p.kid(k, i), ARG) }
                }
                p.gap(); p.put("[");
                for i in m + 1..key.n as usize { p.gap(); if i > m + 1 { p.put("| ") } p.term(p.kid(k, i), TOP) }
                p.put(" ]")
            }),
            AN::Case(c, sh, _) => {
                let (sh, AN::Global(c, _)) = (self.text(sh), self.o.n(c)) else { crate::fail!("print", "a case without a constructor") };
                let b = self.kid(k, 0);
                self.lams(b, sh.len(), |p, xs| {
                    let name = p.text(c);
                    if let Some(t) = name.strip_prefix('\u{1}') {
                        let (mut xs, mut u) = (xs.iter(), String::new());
                        for w in t.chars() { match w { '$' => u.push_str(xs.next().unwrap()), w => u.push(w) } }
                        let u = if u.starts_with('(') { crate::rec::braces(&u) } else { let b = crate::rec::braces(&format!("({u})")); b.strip_prefix('(').and_then(|b| b.strip_suffix(')')).map_or(b.clone(), String::from) };
                        p.put(&u);
                        return p.put(" ↦ ");
                    }
                    let mut parts = name.split('◌').skip(1).filter(|_| name.starts_with('◌'));
                    if name.starts_with('◌') { p.uses.insert(name.into()); } else { p.global(c) }
                    let (sh, ms, mut field) = (sh.as_bytes(), crate::rec::modes(name), 0);
                    for (i, x) in xs.iter().enumerate() {
                        if sh[i] == b'h' { continue }
                        field += 1;
                        if let Some((m, n)) = ms.as_ref().and_then(|m| m.get(field - 1)).filter(|m| m.0 != Mode::Explicit) {
                            if &**x != "_" { let (l, r) = Self::brackets(*m); p.put(" "); p.put(l); p.put(n); if **x != **n { p.put(" = "); p.put(x) } p.put(r) }
                            continue;
                        }
                        if i > 0 || !name.starts_with('◌') { p.put(" ") }
                        if i > 0 { if let Some(w) = parts.next().filter(|w| !w.is_empty()) { p.put(w); p.put(" ") } }
                        match xs.get(i + 1) { Some(h) if sh[i + 1] == b'h' && &**h != "_" => { p.put("("); p.put(x); p.put(" → "); p.put(h); p.put(")") } _ => p.put(x) }
                    }
                    p.put(" ↦ ")
                })
            }
            AN::Raw(t, _) if self.text(t)[1..].starts_with("split ") => self.split(k, prec),
            AN::Raw(t, _) if matches!(self.text(t), "ikeep$" | "i$," | "i$, " | "c$:") => self.term(self.kid(k, 0), prec),
            AN::Raw(t, _) => self.paren(prec > TOP, |p| {
                let (mut rest, mut i) = (p.text(t)[1..].trim_start(), 0);
                if rest.get(1..5) == Some("elim") { rest = &rest[1..] }
                if rest == "$g only ($,)" && matches!(p.node(p.kid(k, 1)), AN::Var(_)) { rest = "$g only $" }
                while let Some(at) = rest.find('$') {
                    p.put_level(&rest[..at]);
                    rest = &rest[at + 1..];
                    let (x, dots) = (p.kid(k, i), rest.bytes().take_while(|&b| b == b'.').count());
                    i += 1;
                    if dots > 0 { rest = &rest[dots..]; p.lams(x, dots, |p, xs| { p.put(&xs.join(" ")); p.put(". ") }) }
                    else if let (Some(r), AN::Global(g, _)) = (rest.strip_prefix('g'), match p.node(x) { AN::Site(_, y) => p.o.n(y), n => n }) { rest = r; p.global(g) }
                    else if let Some(r) = rest.strip_prefix([',', ':']) { rest = r; p.term(x, TOP) }
                    else if let Some(r) = rest.strip_prefix(';') { rest = r; p.term(x, ARG + 1) }
                    else { p.term(x, ARG + 1) }
                }
                p.put_level(rest.split('\u{7}').next().unwrap())
            }),
            _ => unreachable!(),
        }
    }
    /// A last λ needs no brackets where nothing follows it.
    fn trailing(&self, mut x: u32, prec: Prec) -> bool { while self.plain(x) && matches!(self.node(x), AN::Mark(..)) { x = self.kid(x, 0) } self.opts.readable && (prec == TOP || prec > APP) && self.plain(x) && matches!(self.node(x), AN::Lam(..) | AN::TLam(..)) }
    /// An operator between its arguments.
    fn operator(&mut self, h: u32, xs: &[u32], prec: Prec, end: bool) -> bool {
        if h & ATOM == 0 { return false }
        let g = match self.o.n(h & !ATOM) { AN::Site(_, x) => self.o.n(x), n => n };
        let AN::Global(g, l) = g else { return false };
        let name = self.text(g);
        let n = name.matches('◌').count();
        if let (2, 1, true, Some((name, own))) = (n, xs.len(), name.starts_with('◌') && name.ends_with('◌') && name != "◌-◌", self.infix(h)) { self.put_section(name, own, Some(xs[0]), None); return true }
        if n == 0 || xs.len() < n || !self.text(l).is_empty() { return false }
        let parts: Vec<&str> = name.split('◌').collect();
        let (left, right) = (parts[0].is_empty(), parts[n].is_empty());
        let (assoc, own) = if left || right { let Some((a, p)) = (self.opts.fixity)(name) else { return false }; (a, op(p)) } else { ('n', if parts[0] == "∣" { APP } else { ARG }) };
        let more = xs.len() > n;
        // the same sign opens and closes
        let bar = if parts[0] == "‖" { Some(0) } else if parts.contains(&"∣") { Some(1) } else { None };
        let nested = bar.is_some_and(|b| self.bars[b] > 0);
        let (bar, par) = (bar.filter(|_| !left), nested || if more { own < ARG } else { prec > own });
        if !self.uses.contains(name) { self.uses.insert(name.into()); }
        self.paren(more && prec > APP, |p| {
            p.paren(par, |p| {
                if let Some(b) = bar { p.bars[b] += 1 }
                for (i, &x) in xs[..n].iter().enumerate() {
                    if !parts[i].is_empty() {
                        if i > 0 { p.gap() }
                        p.put(parts[i]); p.put(" ")
                    }
                    let same = |c: char| assoc == c && p.fixity_of(x) == Some((c, own));
                    let at = if i == 0 && left { if same('l') { own } else { own + 1 } } else if i + 1 == n && right { if same('r') { own } else { own + 1 } } else if { let mut y = x; while p.plain(y) && matches!(p.node(y), AN::Mark(..)) { y = p.kid(y, 0) } p.plain(y) && matches!(p.node(y), AN::Raw(s, _) if ["rw ", "simp "].iter().any(|w| p.text(s)[1..].starts_with(w))) } { TOP } else { op(0) };
                    // Lean reads 𝓝 f x and f x ⁻¹ the other way
                    let at = if n == 1 && own >= op(1000) && at == own + 1 { ARG } else { at };
                    p.end = i + 1 == n && right && (par || !more && (end || prec == TOP)) && (at < ARG || p.trailing(x, TOP));
                    let at = if p.end && p.trailing(x, TOP) { TOP } else { at };
                    p.term(x, at);
                    p.end = false;
                }
                if let Some(b) = bar { p.bars[b] -= 1 }
                if !right { p.put(" "); p.put(parts[n]) }
            });
            for (i, &x) in xs.iter().enumerate().skip(n) { p.gap(); let last = i + 1 == xs.len() && p.trailing(x, if end { TOP } else { prec }); p.term(x, if last { TOP } else { ARG }) }
        });
        true
    }
    /// The operator at h, if it can stand between its arguments: its name and precedence.
    fn infix(&self, h: u32) -> Option<(&'a str, Prec)> {
        if h & ATOM == 0 { return None }
        let g = match self.o.n(h & !ATOM) { AN::Site(_, x) => self.o.n(x), n => n };
        let AN::Global(g, l) = g else { return None };
        let name = self.text(g);
        if !self.text(l).is_empty() || name.contains('，') || self.hidden.contains_key(name) { return None }
        Some((name, op((self.opts.fixity)(name)?.1)))
    }
    fn put_section(&mut self, name: &'a str, own: Prec, left: Option<u32>, right: Option<u32>) {
        if !self.uses.contains(name) { self.uses.insert(name.into()); }
        // a blank in a section would stand under its binder
        if left.is_some_and(|x| matches!(self.node(x), AN::Global(g, _) if self.text(g) == "_")) {
            return self.paren(true, |p| { p.put(name); p.put(" _") })
        }
        self.paren(left.or(right).is_some(), |p| {
            if let Some(x) = left { p.term(x, own + 1); p.put(" ") }
            p.put(if left.is_some() { &name['◌'.len_utf8()..] } else if right.is_some() { &name[..name.len() - '◌'.len_utf8()] } else { name });
            if let Some(x) = right { p.put(" "); p.term(x, own + 1) }
        })
    }
    /// λ x y. x * y as ◌*◌, λ x. a * x as (a *◌), λ x. x * a as (◌* a)
    fn section(&mut self, k: u32) -> bool {
        let (mut vs, mut j) = (vec![], k);
        while let (AN::Lam(v, _), true) = (self.node(j), vs.len() < 2) { if self.has_lets(j) || j != k && !self.plain(j) { return false } vs.push(v); j = self.kid(j, 0) }
        let mut xs = vec![];
        while self.plain(j) && matches!(self.node(j), AN::App(..)) { xs.push(self.kid(j, 1)); j = self.kid(j, 0) }
        xs.reverse();
        let Some((name, own)) = self.infix(j) else { return false };
        if name.matches('◌').count() != xs.len() { return false }
        let is = |p: &Self, x: u32, v: V| p.node(x) == AN::Var(v);
        let free = |p: &Self, x: u32, v: V| if x & ATOM != 0 { !is(p, x, v) } else { !p.uses_var(p.keys[x as usize].node, v) };
        if vs.len() == xs.len() && xs.iter().zip(&vs).all(|(&x, &v)| is(self, x, v)) && (vs.len() == 1 || vs[0] != vs[1]) { self.put_section(name, own, None, None); return true }
        if vs.len() != 1 || xs.len() != 2 || !name.starts_with('◌') || !name.ends_with('◌') { return false }
        if is(self, xs[1], vs[0]) && free(self, xs[0], vs[0]) && name != "◌-◌" { self.put_section(name, own, Some(xs[0]), None) }
        else if is(self, xs[0], vs[0]) && free(self, xs[1], vs[0]) { self.put_section(name, own, None, Some(xs[1])) } else { return false }
        true
    }
    fn fixity_of(&self, mut x: u32) -> Option<(char, Prec)> {
        while self.plain(x) && match self.node(x) { AN::App(..) | AN::Mark(..) => true, AN::Raw(t, _) => matches!(self.text(t), "i$," | "i$, " | "c$:"), _ => false } { x = self.kid(x, 0) }
        let n = match self.node(x) { AN::Site(_, y) => self.o.n(y), n => n };
        let AN::Global(g, _) = n else { return None };
        (self.opts.fixity)(self.text(g)).map(|(a, p)| (a, op(p)))
    }
    /// Lean's → binds tighter than ↔ and ⟶, and takes the right side of a bundled arrow: beside a plain → these stand in brackets.
    fn beside_arrow(&self, a: A, left: bool, prec: Prec) -> Prec {
        let Some(g) = self.head_name(a) else { return prec };
        let Some((assoc, p)) = (self.opts.fixity)(g) else { return prec };
        let loose = p == 0 || (5..25).contains(&p);
        if if left { g.ends_with('◌') && (loose || p == 25 && (assoc == 'r' || g.starts_with("◌→") || g.starts_with("◌↪"))) } else { g.starts_with('◌') && loose } { prec.max(op(26)) } else { prec }
    }
    fn head_name(&self, mut a: A) -> Option<&'a str> {
        if !self.opts.readable { return None }
        loop {
            match self.o.n(a) {
                AN::App(f, _) | AN::Mark(_, f) | AN::Site(_, f) => a = f,
                AN::Raw(t, xs) if matches!(self.text(t), "ikeep$" | "i$," | "i$, " | "c$:") => a = self.list(xs)[0],
                AN::Unfold(k, e) if k == INLINE || self.unfolds.get(&k).is_some_and(|u| u.is_empty()) => a = e,
                AN::Global(g, _) => return Some(self.text(g)),
                _ => return None,
            }
        }
    }
    /// Is b a ↔ behind premises that nothing names? antt fmt drops brackets round it, so the premises take names: (h : P) → a ↔ b.
    fn before_iff(&self, mut b: A) -> bool {
        while let AN::Pi(Mode::Explicit, v, _, c) = self.o.n(b) { if self.uses_var(c, v) { return false } b = c }
        matches!(self.head_name(b), Some("◌↔◌" | "◌⟺◌"))
    }
    fn head(&mut self, h: u32) {
        if self.plain(h) && matches!(self.node(h), AN::Lam(..) | AN::Tuple(_) | AN::Record(..)) { crate::fail!("print", "an application whose head has no type") }
        self.term(h, if matches!(self.node(h), AN::Coe(..)) { ARG } else { APP })
    }
    fn binder(&mut self, k: u32, v: V, b: A, op: &str, left: Prec, right: Prec) {
        // Operators of levels 5 to 35 bind tighter than × here, and in Lean most bind looser (⟶, ⥤, →r), so they get parentheses.
        let loose = |p: &Self, i: usize, at: Prec| if op == " ×" && p.fixity_of(p.kid(k, i)).is_some_and(|f| (self::op(5)..=self::op(35)).contains(&f.1)) { ARG } else { at };
        let (left, right) = (loose(self, 0, left + 1), loose(self, 1, right));
        if !self.uses_var(b, v) && !(op == " →" && self.before_iff(b)) {
            let (left, right) = match self.node(k) { AN::Pi(_, _, t, b) => (self.beside_arrow(t, true, left), if self.has_lets(k) { right } else { self.beside_arrow(b, false, right) }), _ => (left, right) };
            self.term(self.kid(k, 0), left); self.put(op); self.gap(); return self.body(k, self.kid(k, 1), right)
        }
        let mark = self.trail.len();
        if self.opts.readable && op == " →" { return self.arrows(k) }
        let s = self.fresh_over(v, b, &[]);
        self.put("("); self.put(&s); self.put(" : "); self.term(self.kid(k, 0), TOP); self.put(")"); self.put(op); self.gap();
        let old = vec![self.set(v, s)];
        self.body(k, self.kid(k, 1), right);
        self.unset(old); self.release(mark)
    }

    /// (x y : A) (z : B) → C
    fn arrows(&mut self, mut k: u32) {
        let (mark, mut old) = (self.trail.len(), vec![]);
        let next = |p: &Self, k: u32| { let x = p.kid(k, 1); if !p.has_lets(k) && p.plain(x) && matches!(p.node(x), AN::Pi(_, v, _, b) if p.uses_var(b, v) || p.before_iff(b)) { Some(x) } else { None } };
        let mut all: Vec<Rc<str>> = vec![];
        loop {
            let (first, AN::Pi(_, v, t, b)) = (k, self.node(k)) else { unreachable!() };
            let mut vs = vec![v];
            while let Some(x) = next(self, k) { match self.node(x) { AN::Pi(_, w, u, _) if u == t && !vs.iter().any(|&y| self.uses_var(t, y)) => { vs.push(w); k = x } _ => break } }
            let mut names: Vec<Rc<str>> = vec![];
            for &v in &vs { let s = if self.uses_var(b, v) || vs.len() > 1 && !self.before_iff(b) { self.fresh_over(v, b, &all) } else { self.fresh("h".into(), false) }; all.push(s.clone()); names.push(s) }
            self.put("("); self.put(&names.join(" ")); self.put(" : "); self.term(self.kid(first, 0), TOP); self.put(")");
            for (v, s) in vs.into_iter().zip(names) { old.push(self.set(v, s)) }
            match next(self, k) { Some(x) => { self.gap(); k = x } None => break }
        }
        self.put(" →"); self.gap();
        self.body(k, self.kid(k, 1), TOP);
        self.unset(old); self.release(mark)
    }

    // Declarations
    /// Binders side by side; those of one kind and type share their brackets. Their names stay.
    fn binders(&mut self, bs: &[Binder]) {
        let mut i = 0;
        while i < bs.len() {
            let (b, mut j) = (&bs[i], i + 1);
            let fv = self.info(b.ty).fv;
            while j < bs.len() && bs[j].mode == b.mode && bs[j].ty == b.ty && !bs[i..j].iter().any(|x| self.has(fv, x.var)) { j += 1 }
            let (l, r) = Self::brackets(b.mode);
            if i > 0 { self.gap() }
            self.put(l);
            let names: Vec<Rc<str>> = bs[i..j].iter().map(|x| self.fixed(&x.name)).collect();
            self.put(&names.join(" ")); self.put(" : "); self.root(b.ty, TOP, self.opts.sig_tree); self.put(r);
            for (x, s) in bs[i..j].iter().zip(names) { self.name.insert(x.var, s); }
            i = j;
        }
    }
    /// A type whose outer binders may be implicit.
    fn telescope(&mut self, t: A) { self.telescope_to(t, false, false) }
    /// all: no let stands between the binders, as in a constructor's type. premise: it follows an unnamed premise.
    fn telescope_to(&mut self, mut t: A, all: bool, mut premise: bool) {
        let (mut bs, mut last, mut u) = (vec![], 0, t);
        self.info(t);
        while let AN::Pi(m, v, a, b) = self.o.n(u) { bs.push((m, v, a, b)); if all || m != Mode::Explicit { last = bs.len() } u = b }
        let (mark, mut old, tree) = (self.trail.len(), vec![], if all { u32::MAX } else { self.opts.sig_tree });
        for &(m, v, a, b) in &bs[..last] {
            let (l, r) = Self::brackets(m);
            t = b;
            premise = m == Mode::Explicit && !self.uses_var(b, v);
            if premise { self.root(a, self.beside_arrow(a, true, TIMES + 1), tree); self.put(" →"); self.gap(); continue }
            let s = if m == Mode::Explicit { self.fresh_var(v) } else { self.fixed(self.text(self.o.vars[v as usize].hint)) };
            self.put(l); self.put(&s); self.put(" : "); self.root(a, TOP, tree); self.put(r); self.put(" →"); self.gap();
            old.push(self.set(v, s));
        }
        self.root(t, if premise { self.beside_arrow(t, false, TOP) } else { TOP }, tree);
        self.unset(old); self.release(mark)
    }
    fn take_text(&mut self) -> String {
        self.line = 0;
        std::mem::take(&mut self.s)
    }
    fn take_uses(&mut self, own: &[String]) -> Vec<String> {
        let mut v: Vec<String> = self.uses.drain().filter(|x| !matches!(x.as_str(), "_" | "𝕀" | "𝔽") && !own.contains(x)).collect();
        v.sort();
        v
    }
    fn survey(&mut self, s: &'a Slot) {
        self.who = &s.name;
        for b in &s.binders { self.info(b.ty); }
        self.info(s.result);
        match &s.body {
            Body::Term(t) => { self.info(*t); }
            Body::Record(fs) => for f in fs { self.info(f.2); },
            Body::Data { ctors, .. } => { self.inside.insert(&s.name); for c in ctors { self.info(c.1); self.globals.insert(&c.0); } }
            _ => {}
        }
        self.globals.insert(&s.name);
        self.who = &s.name;
        for l in &mut self.levels { while s.binders.iter().any(|b| b.name == l.1) { l.1.push('\'') } }
        for u in &s.unfolding { self.globals.insert(u); }
    }
    /// The signature, or the whole of a data type or record, at this indentation.
    fn sig(&mut self, s: &Slot, pad: usize, marks: bool) {
        let levels: Vec<String> = s.levels.iter().map(|l| self.levels.iter().find(|p| p.0 == *l).map_or(l, |p| &p.1).clone()).collect();
        for l in &levels { let l: Rc<str> = l.as_str().into(); self.take(l.clone(), l); }
        let head = if levels.is_empty() { s.name.clone() } else { format!("{} {{{}}}", s.name, levels.join(" ")) };
        self.indent = pad + 4;
        let params = match &s.body { Body::Record(_) => Some(("record", s.binders.len())), Body::Data { params, .. } => Some(("data", *params)), _ => None };
        let binders = written(s);
        let rest = match params {
            Some((w, n)) => { self.put("pub "); self.put(w); self.put(" "); self.put(&head); if n > 0 { self.put(" "); self.binders(&binders[..n]) } &binders[n..] }
            None => {
                if s.instance { self.put("instance ") }
                if marks { self.put(marks_of(s)) }
                self.put("pub "); self.put(&head);
                &binders[..]
            }
        };
        self.put(" : ");
        let mark = self.trail.len();
        let (mut rest, mut premise) = (rest, false);
        while !rest.is_empty() {
            let arrow = |b: &Binder| self.opts.readable && b.mode == Mode::Explicit && self.o.anon.contains(&b.var) && !self.uses_var(s.result, b.var) && !rest.iter().any(|x| self.uses_var(x.ty, b.var));
            let n = if self.before_iff(s.result) && rest.iter().all(|b| arrow(b)) { rest.len() } else { rest.iter().take_while(|b| !arrow(b)).count() };
            if n > 0 { self.binders(&rest[..n]) } else { let x = self.fixed(&rest[0].name); self.name.insert(rest[0].var, x); self.root(rest[0].ty, self.beside_arrow(rest[0].ty, true, ARROW + 1), self.opts.sig_tree) }
            self.put(" →"); self.gap();
            premise = n == 0;
            rest = &rest[n.max(1)..]
        }
        self.telescope_to(s.result, false, premise);
        if params.is_none() { return }
        self.release(mark);
        self.put(" where");
        match &s.body {
            Body::Record(fs) => for (i, (l, v, t)) in fs.iter().enumerate() {
                self.indent = pad + 2; self.newline(); self.indent = pad + 6;
                self.put("pub "); self.put(l);
                let x = if self.free(l) && !l.starts_with(|c: char| c.is_ascii_digit()) { let l: Rc<str> = l.as_str().into(); self.take(l.clone(), l) } else { let x = self.fresh_var(*v); self.put(" as "); self.put(&x); x };
                self.put(" : "); self.telescope(*t);
                self.name.insert(*v, x);
                if crate::rec::opened(self.o, s, i, *t) { self.indent = pad + 2; self.newline(); self.put("pub open "); self.put(l); self.put(" use *") }
            },
            Body::Data { ctors, .. } => for (c, t) in ctors {
                self.indent = pad + 2; self.newline(); self.indent = pad + 6;
                self.put(c); self.put(" : "); self.telescope_to(*t, true, false);
            },
            _ => {}
        }
    }
    fn clauses(&mut self, s: &Slot, cons: List, cases: List, pad: usize) {
        for &c in self.list(cons) { if let AN::Global(g, _) = self.o.n(c) { self.uses.insert(self.text(g)[1..].into()); } }
        for (i, &c) in self.list(cases).iter().enumerate() {
            let AN::Case(g, sh, b) = self.o.n(c) else { unreachable!() };
            let (AN::Global(g, _), n) = (self.o.n(g), self.text(sh).len()) else { unreachable!() };
            if i > 0 { self.indent = pad; self.newline() }
            self.indent = pad + 2;
            self.rooted(b, self.opts.body_tree, n);
            let head = |p: &mut Self, xs: &[Rc<str>]| {
                let mut xs = xs.iter();
                p.put(&s.name);
                let mut words: Vec<(String, Option<String>)> = vec![];
                for w in p.text(g).split(' ').skip(1) {
                    if let Some(k) = w.strip_prefix('@') {
                        let x = &s.binders[k.parse::<usize>().unwrap()];
                        let (l, r) = if x.mode == Mode::Explicit { ("", "") } else if p.opts.readable && !p.uses_var(b, x.var) && !p.called(b).iter().any(|h| p.uses_var(h.1, x.var) || p.uses_var(h.2, x.var)) { continue } else { Self::brackets(x.mode) };
                        words.push((format!("{l}{}{r}", x.name), Some(x.name.clone()).filter(|_| !l.is_empty())));
                        continue;
                    }
                    let mut t = String::new();
                    for c in w.chars() { match c { '$' => t.push_str(xs.next().unwrap()), c => t.push(c) } }
                    let t = match t.split_once("\u{2}=\u{2}") { Some((l, r)) if !l.contains('(') => { let end = r.chars().next_back().unwrap(); let p = crate::rec::braces(&r[..r.len() - end.len_utf8()]); format!("{l} = {}{end}", p.strip_prefix('(').and_then(|p| p.strip_suffix(')')).filter(|p| !p.contains(',')).unwrap_or(&p)) } _ => crate::rec::braces(&t) };
                    if t.ends_with("= _}") || t.ends_with("= _⦄") { continue }
                    let label = t.strip_prefix(['{', '⦃']).map(|x| x.split([' ', '}', '⦄']).next().unwrap().to_string());
                    words.push((t, label));
                }
                for i in crate::sig::order(&s.name, words.iter().map(|w| w.1.as_deref())).unwrap_or_else(|| (0..words.len()).collect()) { p.put(" "); p.put(&words[i].0) }
                p.put(" = ")
            };
            if n == 0 { head(self, &[]); self.term(0, TOP) } else { self.beside = s.binders.iter().map(|b| b.name.as_str().into()).collect(); self.lams(0, n, head) }
            self.helpers(s, b, pad)
        }
    }
    fn as_clauses(&self, t: A) -> Option<(List, List)> { match self.o.n(t) { AN::Elim(x, cons, cases) if matches!(self.o.n(x), AN::Global(g, _) if self.text(g) == crate::clauses::CLAUSES) => Some((cons, cases)), _ => None } }
    /// The helpers that b calls, the first first.
    fn called(&self, b: A) -> Vec<(V, A, A)> {
        let mut r: Vec<(V, A, A)> = vec![];
        for &h in self.helpers.iter().rev() { if self.uses_var(b, h.0) || r.iter().any(|x| self.uses_var(x.2, h.0)) { r.push(h) } }
        r.reverse();
        r
    }
    fn helpers(&mut self, s: &Slot, b: A, pad: usize) {
        let (hs, all) = (self.called(b), std::mem::take(&mut self.helpers));
        for (i, &(v, ty, h)) in hs.iter().enumerate() {
            if i == 0 { self.indent = pad + 2; self.newline(); self.put("where") }
            let (name, (cons, cases)) = (self.name[&v].clone(), self.as_clauses(h).unwrap());
            self.indent = pad + 4; self.newline(); self.indent = pad + 8;
            self.put(&name); self.put(" : "); self.telescope(ty);
            self.indent = pad + 4; self.newline();
            self.clauses(&Slot { name: name.to_string(), binders: vec![], ..s.clone() }, cons, cases, pad + 4)
        }
        self.helpers = all
    }
    fn clause(&mut self, s: &Slot, lhs: &str, mut t: A, pad: usize) {
        while let AN::Let(v, ty, h, b) = self.o.n(t) {
            if self.as_clauses(h).is_none() { break }
            let name = self.fresh("go".into(), false);
            self.name.insert(v, name);
            self.helpers.push((v, ty, h));
            t = b
        }
        if let Some((cons, cases)) = self.as_clauses(t) { return self.clauses(s, cons, cases, pad) }
        self.indent = pad + 2;
        self.put(lhs); self.put(" = ");
        self.root(t, TOP, self.opts.body_tree);
        self.helpers(s, t, pad)
    }
}
fn marks_of(s: &Slot) -> &'static str {
    if s.abbrev { if s.lean.starts_with("TrNote.") && crate::note::is_pattern(&s.name) { "pattern abbrev " } else if s.unfolding.is_empty() { "abbrev " } else { "unfoldable abbrev " } } else if matches!(s.kind, "thm" | "aux" | "opaque") || !s.lean.contains("wrapped._@.") && crate::env::find(&s.lean).is_some_and(|c| matches!(crate::env::decl(c).kind, crate::env::Kind::Opaque(_))) { "" } else { "unfoldable " }
}
fn lhs_of(s: &Slot) -> String { lhs_with(s, |_| true) }
fn lhs_with(s: &Slot, named: impl Fn(V) -> bool) -> String {
    let mut o = s.name.clone();
    for b in &*written(s) { if b.mode != Mode::Explicit && !named(b.var) { continue } match b.mode { Mode::Explicit => write!(o, " {}", b.name), Mode::Implicit => write!(o, " {{{}}}", b.name), Mode::Inst => write!(o, " ⦃{}⦄", b.name) }.unwrap() }
    o
}
fn order_of(s: &Slot) -> Option<Vec<usize>> { if plain(&s.name) { return None } crate::sig::order(&s.name, s.binders.iter().map(|b| Some(&*b.name).filter(|_| b.mode != Mode::Explicit))) }
/// The binders in the order in which they are written.
pub fn written(s: &Slot) -> std::borrow::Cow<'_, [Binder]> { match order_of(s) { Some(o) => o.into_iter().map(|i| s.binders[i].clone()).collect::<Vec<_>>().into(), None => (&s.binders[..]).into() } }
fn declared(s: &Slot) -> Vec<String> {
    let mut v = vec![s.name.clone()];
    if let Body::Data { ctors, .. } = &s.body { v.extend(ctors.iter().map(|c| c.0.clone())) }
    v
}

/// A client's theorems, whose arguments are all explicit.
pub static PLAIN: std::sync::OnceLock<Set<String>> = std::sync::OnceLock::new();
fn plain(name: &str) -> bool { PLAIN.get().is_some_and(|p| p.contains(name)) }
/// The binders, with those that the result and the proof begin with, and what follows them.
fn chain_of(o: &Out, bs: &[Binder], mut r: A, mut b: A) -> (Vec<(V, A)>, A, A) {
    let mut bs: Vec<(V, A)> = bs.iter().map(|x| (x.var, x.ty)).collect();
    while let (AN::Pi(Mode::Explicit, v, t, u), AN::Lam(w, c)) = (o.n(r), o.n(b)) { if v != w { break } bs.push((v, t)); (r, b) = (u, c) }
    (bs, r, b)
}
pub fn emit(o: &Out, s: &Slot, opts: &Opts) -> Emitted {
    let explicit = plain(&s.name).then(|| { let mut s = s.clone(); for b in &mut s.binders { b.mode = Mode::Explicit } s });
    let s = explicit.as_ref().unwrap_or(s);
    let mut p = P::new(o, opts);
    p.survey(s);
    if let (Body::Term(b), true) = (&s.body, PLAIN.get().is_some() && s.abbrev && s.unfolding.is_empty() && matches!(s.kind, "thm" | "aux") && s.binders.iter().all(|b| b.mode == Mode::Explicit)) {
        let mut r = s.result;
        while let AN::Pi(Mode::Explicit, _, _, u) = o.n(r) { r = u }
        if p.info(*b).size > opts.body_tree / 2 && !matches!(o.n(*b), AN::Raw(..) | AN::Elim(..)) && !matches!(o.n(r), AN::Pi(..)) {
            let mut e = Emitted { name: s.name.clone(), lean: s.lean.clone(), kind: "thm".into(), ..Default::default() };
            p.both(s, *b, &declared(s), &mut e);
            return e;
        }
    }
    p.sig(s, 0, true);
    let mut e = Emitted { name: s.name.clone(), lean: s.lean.clone(), kind: s.kind.into(), sig: p.take_text(), ..Default::default() };
    let own = declared(s);
    match &s.body {
        Body::Record(_) | Body::Data { .. } => { e.kind = "data".into(); if own.len() > 1 { e.names = own.clone() } }
        Body::Hole => {}
        Body::Term(t) => {
            // a Raw "cNelim …" takes the last N binders itself
            let mut b = *t;
            while let AN::Mark(_, x) | AN::Let(_, _, _, x) | AN::Inst(_, x) = o.n(b) { b = x }
            let taken = if let AN::Raw(x, _) = o.n(b) { o.text(x)[1..].chars().next().and_then(|c| c.to_digit(10)).filter(|_| o.text(x)[2..].starts_with("elim")).unwrap_or(0) } else { 0 };
            let s = &Slot { binders: s.binders[..s.binders.len() - taken as usize].to_vec(), ..s.clone() };
            let lhs = if opts.readable { lhs_with(s, |v| p.uses_var(*t, v)) } else { lhs_of(s) };
            let thm = matches!(s.kind, "thm" | "aux");
            if thm { e.kind = "thm".into() }
            if thm { e.uses = p.take_uses(&own) }
            if !s.unfolding.is_empty() { p.put("unfolding"); p.indent = 4; for u in &s.unfolding { p.gap(); p.put(u); p.uses.insert(u.clone()); } p.indent = 0; p.newline() }
            p.clause(s, &lhs, *t, 0);
            if thm { e.term = p.take_text(); e.term_uses = p.take_uses(&own); return e }
            e.body = p.take_text();
        }
    }
    e.uses = p.take_uses(&own);
    e.shared = !p.lettexts.is_empty();
    e
}
/// The parts of a that a let binds with no type, the newest first. vars are bound around a.
pub fn untyped(o: &Out, a: A, opts: &Opts, vars: &[V], body: bool) -> Vec<A> {
    let mut p = P::new(o, opts);
    for &v in vars { p.name.insert(v, "x".into()); }
    p.rooted(a, if body { opts.body_tree } else { opts.sig_tree }, 0);
    p.keys.iter().filter(|k| k.bound && k.states == 0 && !matches!(o.n(k.node), AN::Ann(..))).map(|k| k.node).collect()
}
/// The same for a statement and its proof that share their lets.
pub fn untyped_both(o: &Out, s: &Slot, b: A, opts: &Opts) -> Vec<A> {
    let mut p = P::new(o, opts);
    p.survey(s);
    let (bs, r, b) = chain_of(o, &s.binders, s.result, b);
    p.decide_both(&bs, r, b);
    p.keys.iter().filter(|k| k.bound && k.states == 0 && !matches!(o.n(k.node), AN::Ann(..))).map(|k| k.node).collect()
}
/// A mutual block, of types or of functions, as one slot of kind "text".
pub fn emit_mutual(o: &Out, ss: &[&Slot], opts: &Opts) -> Emitted {
    let own: Vec<String> = ss.iter().flat_map(|s| declared(s)).collect();
    if ss[0].kind == "ruleset" {
        let s = ss[0];
        return Emitted { name: s.name.clone(), lean: s.lean.clone(), kind: "text".into(), sig: format!("pub ruleset {} = ({})", s.name, s.unfolding.join(", ")), uses: s.unfolding.clone(), names: own, ..Default::default() }
    }
    let (mut text, mut uses) = (String::new(), vec![]);
    if let Body::Term(_) = ss[0].body { text.push_str(marks_of(ss[0])) }
    text.push_str("mutual");
    let mut line: Vec<&String> = ss.iter().flat_map(|s| &s.unfolding).collect();
    line.sort(); line.dedup();
    if !line.is_empty() { text.push_str("\n  unfolding"); for u in line { text.push(' '); text.push_str(u); uses.push(u.clone()) } }
    for s in ss {
        let mut p = P::new(o, opts);
        for x in ss { p.survey(x) }
        p.indent = 2; p.newline();
        p.sig(s, 2, false);
        if let Body::Term(t) = s.body { p.indent = 2; p.newline(); p.clause(s, &lhs_of(s), t, 2) }
        text.push_str(&p.take_text());
        uses.extend(p.take_uses(&own));
    }
    uses.sort(); uses.dedup();
    Emitted { name: ss[0].name.clone(), lean: ss[0].lean.clone(), kind: "text".into(), sig: text, uses, names: own, ..Default::default() }
}

pub fn quote(s: &str, o: &mut String) {
    o.push('"');
    for c in s.chars() {
        match c { '"' => o.push_str("\\\""), '\\' => o.push_str("\\\\"), '\n' => o.push_str("\\n"), c if (c as u32) < 32 => write!(o, "\\u{:04x}", c as u32).unwrap(), c => o.push(c) }
    }
    o.push('"')
}
/// The readable fields, for json's more: the texts, the names that they use, and the instances that they leave out.
pub fn readable(e: &Emitted, inst: &[String], term_inst: &[String], module_of: &dyn Fn(&str) -> String) -> String {
    let mut o = String::new();
    for (k, v) in [(",\"rsig\":", &e.sig), (",\"rbody\":", &e.body), (",\"rterm\":", &e.term)] { if !v.is_empty() { o.push_str(k); quote(v, &mut o) } }
    for (k, us) in [(",\"ruses\":[", &e.uses[..]), (",\"rterm_uses\":[", &e.term_uses), (",\"rinst\":[", inst), (",\"rterm_inst\":[", term_inst)] {
        o.push_str(k);
        let mut first = true;
        for u in us { let m = module_of(u); if m == "Prim" { continue } if !first { o.push(',') } first = false; o.push('['); quote(u, &mut o); o.push(','); quote(&m, &mut o); o.push(']') }
        o.push(']');
    }
    o
}
/// The slot's JSON line. module_of gives a name's whole module; names of Prim are left out. more: further fields, each behind a comma.
pub fn json(e: &Emitted, range: (u32, u32), module_of: &dyn Fn(&str) -> String, more: &str) -> String {
    let mut o = String::with_capacity(e.sig.len() + e.body.len() + e.term.len() + 300);
    for (k, v) in [("{\"name\":", &e.name), (",\"lean\":", &e.lean), (",\"kind\":", &e.kind), (",\"sig\":", &e.sig), (",\"body\":", &e.body)] { o.push_str(k); quote(v, &mut o) }
    if !e.term.is_empty() { o.push_str(",\"term\":"); quote(&e.term, &mut o) }
    for (k, us) in [(",\"uses\":[", &e.uses), (",\"term_uses\":[", &e.term_uses)] {
        o.push_str(k);
        let mut first = true;
        for u in us { let m = module_of(u); if m == "Prim" { continue } if !first { o.push(',') } first = false; o.push('['); quote(u, &mut o); o.push(','); quote(&m, &mut o); o.push(']') }
        o.push(']');
    }
    if !e.names.is_empty() { o.push_str(",\"names\":["); for (i, n) in e.names.iter().enumerate() { if i > 0 { o.push(',') } quote(n, &mut o) } o.push(']') }
    write!(o, ",\"from\":{},\"to\":{}{more}}}", range.0, range.1).unwrap();
    o
}
