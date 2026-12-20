// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cuts large proofs into lemmas while tr.rs translates them, so that antt can check each part in little time and memory.
//! run.rs translates each item through `translate` here, which tries again with smaller parts if the text is still too long.
use crate::base;
use crate::kernel::T;
use crate::level;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::LazyLock;

/// A part of this many nodes becomes a lemma at the first try.
const FIRST_LIMIT: usize = 12_000;
/// A slot is too long if its text, or its fill_cost, passes these.
const BYTES: usize = 900_000;
const FILL: usize = 10_000_000;
/// An estimate of antt's work on what the text leaves out (the types of λs and records, the ends of paths).
/// Each such place costs one step for each let in scope.
fn fill_cost(t: &str) -> usize {
    let (mut open, mut lets, mut sum) = (vec![], 0, 0);
    for w in t.split([' ', '\n']) {
        let core = w.trim_start_matches('(');
        for _ in core.len()..w.len() { open.push(lets) }
        match core { "let" => lets += 1, "λ" | "coe" | "record" => sum += lets, _ => if core.ends_with("-con") { sum += lets } }
        for _ in core.bytes().filter(|&b| b == b')') { lets = open.pop().unwrap_or(lets) }
    }
    sum
}
thread_local! { static LIMIT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) } }
/// The limit that served for an item, for its next translation.
static CHOSEN: LazyLock<std::sync::Mutex<Map<level::ItemId, usize>>> = LazyLock::new(Default::default);
/// The slots of an item. If the translation fails, it is tried again without the rules of lines.rs.
pub fn translate(t: &mut Tr, i: level::ItemId) -> crate::decl::Done {
    let chosen = CHOSEN.lock().unwrap().get(&i).copied();
    let mut limit = chosen.unwrap_or(FIRST_LIMIT);
    loop {
        LIMIT.set(limit);
        let mut d = t.translate(i, true);
        if d.fail.is_some() && crate::lines::on() { crate::lines::OFF.set(true); d = t.translate(i, true); crate::lines::OFF.set(false) }
        if chosen.is_some() || t.l.o.nodes.len() < 4000 { return d }
        let unfolds = |k: u32| t.l.split.unfolds[k as usize].clone();
        let opts = crate::print::Opts::new(&unfolds);
        let long = |s: &Slot| matches!(s.kind, "thm" | "aux")
            && attempt(|| crate::print::emit(&t.l.o, s, &opts)).map_or(true, |e| e.sig.len() + e.term.len() > BYTES || fill_cost(&e.term) > FILL);
        if limit < 300 || !d.slots.iter().any(long) { CHOSEN.lock().unwrap().insert(i, limit); return d }
        limit /= 3;
    }
}
#[derive(Default)]
pub struct Split {
    /// The number of nodes that went into lemmas or were made in vain.
    gone: usize,
    /// The weight of the last part that was left in place. The next try waits for a part that weighs half as much again.
    refused: usize,
    /// The total size of the statements of the steps (see long_step) that were left in place.
    load: usize,
    /// The step that is being made.
    inside: Option<(Sh, E, bool)>,
    /// The steps that became lemmas, each as the lemma at its locals.
    pub steps: Map<(Sh, E, bool), (A, T)>,
    /// The same lemmas by their closed statements, each with the locals whose codes it takes.
    pub closed: Map<(Sh, bool, E, Vec<u32>), (A, Vec<bool>, T)>,
    /// The whole proof, if the item is a theorem. It doesn't become a lemma.
    pub whole: Option<E>,
    /// The names for AN::Unfold, by its key.
    pub unfolds: Vec<Vec<String>>,
}
impl Tr {
    /// The number of nodes made so far for what stays in the item's own text.
    pub fn weight(&self) -> usize { self.l.o.nodes.len() - self.l.split.gone }
    /// r, the translation of e, proves p in the shape s with the trace t, and the weight was `from` before r was made.
    /// Gives r and t, or the use of a new lemma and its trace.
    pub fn split(&mut self, r: A, e: E, p: E, s: Sh, t: T, from: usize) -> (A, T) {
        let (w, limit) = (self.weight() - from, LIMIT.get());
        if w < limit / 2 { if w < 100 { self.l.split.refused = 0 } return (r, t) }
        if self.open.is_none() || !self.l.in_proof || w < self.l.split.refused * 3 / 2 || self.l.split.whole == Some(e) { return (r, t) }
        let size = self.l.o.dag_size(&[r]);
        if size < limit { self.l.split.refused = w; return (r, t) }
        self.make_lemma(r, e, p, s, t, from, Some(size))
    }
    /// The step of Tr::across on the proof t. Below FIRST_LIMIT, a long step becomes a lemma that all its uses share.
    pub fn long_step(&mut self, t: A, s: Sh, p: E, enc: bool) -> Option<A> {
        let limit = LIMIT.get();
        if limit >= FIRST_LIMIT || self.open.is_none() || self.l.split.whole.is_none() || !self.l.in_proof || self.l.split.inside == Some((s, p, enc)) { return None }
        if !matches!(self.shape(s), Shape::Ex(_) | Shape::Pi(..) | Shape::And(..) | Shape::Or(..) | Shape::Iff(..)) { return None }
        if let Some(&(f, tr)) = self.l.split.steps.get(&(s, p, enc)) { self.cx.push(tr); return Some(self.l.o.app(f, t)) }
        let form = self.form_ty(s, p);
        if (self.l.o.tree_size(form) as usize) < limit / 8 { return None }
        let xs = self.free_locals(&[p]);
        let key = (s, enc, self.cx.bind(Pi, &xs, p), xs.iter().map(|&x| self.cx.tag(x)).collect::<Vec<u32>>());
        if let Some((mut f, codes, tr)) = self.l.split.closed.get(&key).cloned() {
            for (&x, c) in xs.iter().zip(codes) { for code in [false, true] { if !code || c { let v = self.var(x, code); f = self.l.o.app(f, v) } } }
            self.l.split.steps.insert((s, p, enc), (f, tr));
            self.cx.push(tr);
            return Some(self.l.o.app(f, t));
        }
        let (m, from, load) = (self.cx.mark(), self.weight(), self.l.split.load);
        let h = self.fresh_over(u32::MAX, p, proof_tag(if enc { s } else { EL }), &[p], t);
        let hv = self.var(h, false);
        let outer = self.l.split.inside.replace((s, p, enc));
        let r = self.across(hv, s, p, enc);
        self.l.split.inside = outer;
        self.l.split.load += self.l.o.dag_size(&[form]);
        if self.l.split.load - load >= limit {
            let tr = self.cx.take(m);
            let (r, tr) = self.make_lemma(r, h, p, if enc { EL } else { s }, tr, from, None);
            let AN::App(f, _) = self.l.o.n(r) else { unreachable!() };
            self.l.split.load = load;
            let (mut g, mut args) = (f, Set::default());
            while let AN::App(u, x) = self.l.o.n(g) { args.insert(x); g = u }
            let codes = xs.iter().map(|&x| self.cx.tag(x) == UNBUNDLED && { let c = self.var(x, true); args.contains(&c) }).collect();
            self.l.split.closed.insert(key, (g, codes, tr));
            self.l.split.steps.insert((s, p, enc), (f, tr));
            self.cx.push(tr);
            return Some(self.l.o.app(f, t));
        }
        let (v, low) = (self.v(h, false), self.cx.level(h) * 2);
        Some(self.named_term(t, if enc { s } else { EL }, p, |tr, t| tr.l.o.subst(r, &[(v, t)].into_iter().collect(), low, &mut Map::default())))
    }
    /// The locals in es and in their types, outermost first.
    fn free_locals(&self, es: &[E]) -> Vec<E> {
        let (mut xs, mut todo, mut seen) = (vec![], es.to_vec(), Set::default());
        while let Some(e) = todo.pop() {
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            if let Local(_, t, _) = self.cx.n(e) { xs.push(e); todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
        }
        xs.sort_by_key(|&x| self.cx.level(x));
        xs
    }
    /// As split. If r's size is given, r stays where the statement would be more than half as large.
    fn make_lemma(&mut self, r: A, e: E, p: E, s: Sh, t: T, from: usize, size: Option<usize>) -> (A, T) {
        let w = self.weight() - from;
        let xs = self.free_locals(&[e, p]);
        let (m, before) = (self.cx.mark(), self.l.o.nodes.len());
        let result = self.form_ty(s, p);
        let tys: Vec<A> = xs.iter().map(|&x| self.local_ty(x, false)).collect();
        let all = [&tys[..], &[result]].concat();
        if size.is_some_and(|size| self.l.o.dag_size(&all) * 2 > size) {
            self.cx.drop_to(m);
            self.l.split.gone += self.l.o.nodes.len() - before;
            self.l.split.refused = w;
            return (r, t);
        }
        let m2 = self.cx.mark();
        self.cx.push(t);
        let r = self.wrap(r);
        let codes = self.codes_in(&xs, &[&all[..], &[r]].concat());
        let (t, stated) = (self.cx.take(m2), self.cx.squash(m));
        let both = [t, stated].iter().all(|&t| { let all = self.items_of(t); self.line(&all).is_empty() });
        let m2 = self.cx.mark();
        self.cx.push(t);
        let mut r = if both { r } else { self.state_types(r, None) };
        let t = self.cx.take(m2);
        let (mut bs, mut result) = (vec![], result);
        for (i, &x) in xs.iter().enumerate() {
            bs.push((self.v(x, false), tys[i]));
            if codes[i] { bs.push((self.v(x, true), self.local_ty(x, true))) }
        }
        let extra = self.cx.take(m);
        if both {
            let mut rs: Vec<A> = bs.iter().map(|b| b.1).chain([result, r]).collect();
            self.state_all(&mut rs, Some(&[]));
            (r, result) = (rs.pop().unwrap(), rs.pop().unwrap());
            for (x, t) in bs.iter_mut().zip(rs) { x.1 = t }
        }
        let mut ty = bs.iter().rev().fold(result, |b, &(v, a)| self.l.o.mk(AN::Pi(v, a, b)));
        let (stated, mut needs) = (self.items_of(extra), self.items_of(t));
        if !both { ty = self.state_types(ty, Some(&stated)) }
        self.cx.drop_to(m);
        let shut = self.line(&stated);
        if !shut.is_empty() { self.l.split.unfolds.push(shut); ty = self.l.o.mk(AN::Unfold(self.l.split.unfolds.len() as u32 - 1, ty)) }
        for i in stated { if !needs.contains(&i) { needs.push(i) } }
        let unfolding = self.line(&needs);
        let vs: Vec<V> = bs.iter().map(|b| b.0).collect();
        let body = self.l.o.lams(&vs, r);
        let item = self.l.item;
        let (name, levels) = (base::item_name(item, &format!("aux{}", self.l.aux.len() + 1)), level::level_params(item));
        let f = self.l.o.global(&name, &levels.join(", "));
        self.l.aux.push(Slot { name, lean: String::new(), kind: "aux", levels, binders: vec![], result: ty, body: Body::Term(body), abbrev: false, unfolding, mutual: 0 });
        self.l.split.gone += self.weight() - from;
        self.l.split.refused = 0;
        let args: Vec<A> = vs.iter().map(|&v| self.l.o.var(v)).collect();
        (self.l.o.apps(f, &args), extra)
    }
}
