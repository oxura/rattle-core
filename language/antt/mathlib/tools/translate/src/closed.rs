// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closed terms that many declarations repeat become definitions. antt's kernel then reads and types each of them once.
//! A hash finds the candidates and makes their names. A name is put only for the very term that it stands for.
use crate::level::ItemId;
use crate::out::*;
use crate::prune::*;
use crate::tr::*;
use crate::util::*;
use std::hash::{Hash, Hasher};

/// A term gets a name if it has at least NODES nodes and occurs in at least PLACES declarations.
const NODES: u32 = 5;
pub const PLACES: u32 = 24;

fn h<T: Hash>(x: T) -> u64 { let mut s = FixedHasher::default(); x.hash(&mut s); s.finish() }
fn unmarked(o: &Out, n: AN) -> Option<A> { match n { AN::Unfold(STATED | INLINE, e) => Some(e), AN::Ann(_, e) if matches!(o.n(e), AN::Unfold(STATED, _)) => Some(e), _ => None } }
/// For each node a hash, or 0 if it isn't closed or has other forms than calls, fields, universes and numerals, and its size as a tree.
/// gone marks the applications whose argument is dropped.
pub fn shapes(o: &Out, gone: &[bool]) -> Vec<(u64, u32)> {
    let mut r: Vec<(u64, u32)> = Vec::with_capacity(o.nodes.len());
    for (a, &n) in o.nodes.iter().enumerate() {
        let two = |r: &[(u64, u32)], k: u64, f: A, x: A| { let (f, x) = (r[f as usize], r[x as usize]); if f.0 == 0 || x.0 == 0 { (0, 0) } else { (h((k, f.0, x.0)) | 1, f.1.saturating_add(x.1).saturating_add(1)) } };
        r.push(match n {
            _ if unmarked(o, n).is_some() => r[unmarked(o, n).unwrap() as usize],
            AN::App(f, _) | AN::Named(f, ..) if gone.get(a) == Some(&true) => r[f as usize],
            AN::Global(g, l) if o.text(g) != "_" => (h((o.text(g), o.text(l))) | 1, 1),
            AN::App(f, x) => two(&r, 1, f, x),
            AN::Named(f, _, l, x) => two(&r, h(o.text(l)), f, x),
            AN::Proj(x, l) if r[x as usize].0 != 0 => (h((r[x as usize].0, o.text(l))) | 1, r[x as usize].1.saturating_add(1)),
            AN::Univ(l) => (h((5, o.text(l))) | 1, 1),
            AN::Nat(k) => (h((6, o.nats[k as usize].to_string())) | 1, 1),
            _ => (0, 0),
        });
    }
    r
}
fn roots(s: &Slot) -> Vec<A> { s.binders.iter().map(|b| b.ty).chain([s.result]).chain(match &s.body { Body::Term(b) => Some(*b), _ => None }).collect() }
fn plain(s: &Slot) -> bool { !matches!(s.body, Body::Record(_) | Body::Data { .. }) && s.mutual == 0 }
/// The hashes of the closed terms in the slots, once for each slot. The walk doesn't enter a term for which `stop` is true.
pub fn found(u: &Unit, stop: &dyn Fn(u64) -> bool) -> Vec<u64> {
    let (o, mut r) = (&u.o, vec![]);
    let sh = shapes(o, &[]);
    let (mut stamp, mut at) = (vec![0u32; o.nodes.len()], 0);
    for s in u.slots.iter().filter(|s| plain(s)) {
        at += 1;
        let (mut todo, mut once): (Vec<(A, bool)>, Set<u64>) = (roots(s).into_iter().map(|a| (a, true)).collect(), Set::default());
        while let Some((a, value)) = todo.pop() {
            let n = o.n(a);
            if let Some(e) = unmarked(o, n) { todo.push((e, value)); continue }
            let (x, size) = sh[a as usize];
            if x != 0 && size >= NODES && (value || matches!(n, AN::Proj(..))) { if once.insert(x) { r.push(x) } if stop(x) { continue } }
            if std::mem::replace(&mut stamp[a as usize], at) == at { continue }
            match n { AN::App(f, y) | AN::Named(f, _, _, y) => { todo.push((f, false)); todo.push((y, true)) } n => { o.parts(n, |y| todo.push((y, true))); } }
        }
    }
    r
}
pub fn name(x: u64) -> String { format!("closed-{:012x}", x >> 16) }
/// The level parameters in the terms, sorted.
fn levels(o: &Out, roots: &[A]) -> Vec<String> {
    let (mut r, mut seen, mut todo) = (vec![], Set::default(), roots.to_vec());
    while let Some(a) = todo.pop() {
        if !seen.insert(a) { continue }
        if let AN::Global(_, l) | AN::Univ(l) = o.n(a) { r.extend(o.text(l).split([' ', ',', '(', ')']).filter(|w| !w.is_empty() && !w.starts_with(|c: char| c.is_ascii_digit() || c == '+' || c == '⊔')).map(String::from)) }
        o.parts(o.n(a), |x| todo.push(x));
    }
    r.sort(); r.dedup();
    r
}
impl Tr {
    /// After an item's translation: definitions for its closed terms with these hashes.
    pub fn closed_slots(&mut self, wanted: &Set<u64>, dropped: &Dropped) -> Vec<(u64, Slot)> {
        let sh = shapes(&self.l.o, &gone(&self.l.o, dropped));
        let (mut r, mut seen) = (vec![], Set::default());
        for (a, &(x, _)) in sh.iter().enumerate() {
            if !wanted.contains(&x) || seen.contains(&x) { continue }
            let Some(t) = self.own_type(a as A) else { continue };
            seen.insert(x);
            r.push((x, Slot { name: name(x), lean: String::new(), kind: "def", levels: vec![], binders: vec![], result: t, body: Body::Term(a as A), abbrev: true, unfolding: vec![], mutual: 0 }));
        }
        r
    }
}
/// A definition's levels, and the item after which it stands.
pub struct Entry { pub levels: String, pub after: ItemId }
/// The definitions by hash, their terms in one arena, and the hash of each term there.
#[derive(Default)]
pub struct Entries { pub by_hash: Map<u64, Entry>, terms: Out, of_term: Map<A, u64>, names: Set<String> }
impl Entries {
    /// The node n over the arena's nodes and texts. None if it has another form, or a part that `part` or `text` doesn't give.
    fn moved(o: &Out, n: AN, mut part: impl FnMut(A) -> Option<A>, mut text: impl FnMut(&str) -> Option<Sym>) -> Option<AN> {
        Some(match n {
            AN::Global(g, l) => AN::Global(text(o.text(g))?, text(o.text(l))?),
            AN::App(f, x) => AN::App(part(f)?, part(x)?),
            AN::Named(f, m, l, x) => AN::Named(part(f)?, m, text(o.text(l))?, part(x)?),
            AN::Proj(x, l) => AN::Proj(part(x)?, text(o.text(l))?),
            AN::Univ(l) => AN::Univ(text(o.text(l))?),
            AN::Nat(k) => AN::Nat(text(&o.nats[k as usize].to_string())?),
            _ => return None,
        })
    }
    fn copy(&mut self, o: &Out, a: A, done: &mut Map<A, A>) -> A {
        if let Some(e) = unmarked(o, o.n(a)) { return self.copy(o, e, done) }
        if let Some(&r) = done.get(&a) { return r }
        o.parts(o.n(a), |x| { let r = self.copy(o, x, done); done.insert(x, r); });
        let n = Self::moved(o, o.n(a), |x| Some(done[&x]), |s| Some(self.terms.sym(s))).unwrap();
        self.terms.mk(n)
    }
    /// Adds the term a, unless its name is taken.
    pub fn add(&mut self, x: u64, e: Entry, o: &Out, a: A) {
        if crate::names::is_global(&name(x)) || !self.names.insert(name(x)) { return }
        let t = self.copy(o, a, &mut Map::default());
        self.of_term.insert(t, x);
        self.by_hash.insert(x, e);
    }
    /// For each node of o, the definition whose term it is.
    fn find(&self, o: &Out) -> Vec<Option<u64>> {
        let mut at: Vec<Option<A>> = Vec::with_capacity(o.nodes.len());
        for &n in &o.nodes { at.push(match unmarked(o, n) { Some(e) => at[e as usize], None => Self::moved(o, n, |x| at[x as usize], |s| self.terms.known_sym(s)).and_then(|n| self.terms.known(n)) }) }
        at.into_iter().map(|t| self.of_term.get(&t?).copied()).collect()
    }
}
impl Unit {
    /// Gives slot k the levels of its body, and returns the globals in the body. None if the type has other levels.
    pub fn settle(&mut self, k: usize) -> Option<Vec<String>> {
        let (o, s) = (&self.o, &mut self.slots[k]);
        let Body::Term(b) = s.body else { unreachable!() };
        s.levels = levels(o, &[b]);
        (levels(o, &[b, s.result]) == s.levels).then(|| {
            let (mut r, mut seen, mut todo) = (vec![], Set::default(), vec![b]);
            while let Some(a) = todo.pop() { if let Some(e) = unmarked(o, o.n(a)) { todo.push(e) } else if seen.insert(a) { if let AN::Global(g, _) = o.n(a) { r.push(o.text(g).to_string()) } o.parts(o.n(a), |x| todo.push(x)); } }
            r
        })
    }
    /// Replaces closed terms by their names, except the body that defines a name and the terms that are defined after the item `here`.
    pub fn name_closed(&mut self, entries: &Entries, here: ItemId) {
        let o = &mut self.o;
        let found = entries.find(o);
        let whole: Set<A> = self.slots.iter().filter_map(|s| match s.body { Body::Term(b) if s.name.starts_with("closed-") => Some(b), _ => None }).collect();
        // to has each node with names put for its parts, and as_value has the node's own name if it has one. The head of a named argument needs the first.
        let mut to: Vec<A> = (0..o.nodes.len() as A).collect();
        let mut as_value = to.clone();
        let (mut stamp, mut todo) = (vec![false; o.nodes.len()], self.slots.iter().filter(|s| plain(s)).flat_map(roots).collect::<Vec<A>>());
        let named = |a: usize, n: AN| found[a].filter(|x| matches!(n, AN::App(..) | AN::Named(..) | AN::Proj(..)) && entries.by_hash[x].after != here);
        while let Some(a) = todo.pop() { if !std::mem::replace(&mut stamp[a as usize], true) { o.parts(o.n(a), |x| todo.push(x)); } }
        for a in 0..stamp.len() {
            if !stamp[a] { continue }
            let n = o.nodes[a];
            let m = match n {
                AN::Named(f, m, l, x) => AN::Named(to[f as usize], m, l, as_value[x as usize]),
                n => o.map(n, &mut |_, x| as_value[x as usize]),
            };
            if m != n { to[a] = o.push(m) }
            as_value[a] = to[a];
            if let Some(x) = named(a, n) { let (g, l) = (o.sym(&name(x)), o.sym(&entries.by_hash[&x].levels)); as_value[a] = o.push(AN::Global(g, l)) }
        }
        for s in self.slots.iter_mut().filter(|s| plain(s)) {
            for b in &mut s.binders { b.ty = as_value[b.ty as usize] }
            s.result = as_value[s.result as usize];
            if let Body::Term(b) = &mut s.body { *b = if whole.contains(b) { to[*b as usize] } else { as_value[*b as usize] } }
        }
        self.rebuild(&Dropped::default());
    }
}
