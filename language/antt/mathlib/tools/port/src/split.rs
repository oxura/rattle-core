// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A large part of a proof becomes a lemma of its own.
use crate::base;
use crate::kernel::T;
use crate::level;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::LazyLock;

/// In nodes.
const LIMIT: usize = 12_000;
/// The text of a slot should be shorter.
const BYTES: usize = 900_000;
/// What antt fills in (the types of λs and records, the ends of paths) costs so many steps as there are lets in scope.
fn carried(t: &str) -> usize {
    let (mut open, mut lets, mut sum) = (vec![], 0, 0);
    for w in t.split([' ', '\n']) {
        let core = w.trim_start_matches('(');
        for _ in core.len()..w.len() { open.push(lets) }
        match core { "let" => lets += 1, "λ" | "coe" | "record" => sum += lets, _ => if core.ends_with("-con") { sum += lets } }
        for _ in core.bytes().filter(|&b| b == b')') { lets = open.pop().unwrap_or(lets) }
    }
    sum
}
/// A client's exact text has parts of twice the size: each lemma's statement costs the check.
static SCALE: LazyLock<usize> = LazyLock::new(|| 1 + crate::cases::on() as usize);
thread_local! { static NOW: std::cell::Cell<usize> = const { std::cell::Cell::new(0) } }
static CHOSEN: LazyLock<std::sync::Mutex<Map<level::ItemId, usize>>> = LazyLock::new(Default::default);
/// The slots of an item, with smaller lemmas where a text is too long.
pub fn translate(t: &mut Tr, i: level::ItemId, deep: bool) -> crate::decl::Done {
    let chosen = CHOSEN.lock().unwrap().get(&i).copied();
    let mut limit = chosen.unwrap_or(LIMIT * *SCALE);
    let once = |t: &mut Tr| {
        let mut d = t.translate(i, deep);
        if d.fail.is_some() && crate::lines::on() { crate::lines::OFF.set(true); d = t.translate(i, deep); crate::lines::OFF.set(false) }
        d
    };
    // While the limit is sought, nothing is decompiled.
    let (idle, may) = (crate::dec::IDLE.get(), deep && chosen.is_none());
    let mut seeks = may && matches!(crate::env::decl(level::item_mask(i).0).kind, crate::env::Kind::Thm(v) if crate::env::env().size(v) > 20_000);
    loop {
        NOW.set(limit);
        crate::dec::IDLE.set(idle || seeks);
        let d = once(t);
        crate::dec::IDLE.set(idle);
        if !deep || chosen.is_some() || t.l.o.nodes.len() < 4000 { return if seeks && !idle { once(t) } else { d } }
        t.begin_types();
        let typed: Vec<Slot> = d.slots.iter().map(|s| if crate::stated::on() && matches!(s.kind, "thm" | "aux") { t.with_types(s) } else { s.clone() }).collect();
        let (o, unfolds, over) = (&t.l.o, &t.l.split.unfolds, std::sync::Mutex::new(0f64));
        let measure = |k: usize| {
            let (s, names) = (&typed[k], |k: u32| unfolds[k as usize].clone());
            if !matches!(s.kind, "thm" | "aux") || s.mutual != 0 { return }
            let r = attempt(|| crate::print::emit(o, s, &crate::print::Opts::new(&names))).map_or(9.0, |e| {
                ((e.sig.len() + e.term.len()) as f64 / (BYTES * *SCALE) as f64).max((carried(&e.term) as f64 / 1e7 / *SCALE as f64).sqrt())
            });
            let mut g = over.lock().unwrap();
            *g = g.max(r)
        };
        if d.slots.len() > 8 { parallel(8, d.slots.len(), || (), |_, k| measure(k)) } else { (0..d.slots.len()).for_each(measure) }
        let over = over.into_inner().unwrap();
        if limit < 300 || over <= 1.0 { CHOSEN.lock().unwrap().insert(i, limit); return if seeks && !idle { once(t) } else { d } }
        seeks = may;
        limit /= 3;
    }
}
#[derive(Default)]
pub struct Split {
    /// Nodes that were made for lemmas, or for nothing.
    gone: usize,
    /// The weight at which a part was last found too small beside its statement.
    refused: usize,
    /// The sum of the sizes of the steps that stand in place; the step that is being made; those that are lemmas.
    load: usize,
    inside: Option<(Sh, E, bool)>,
    pub steps: Map<(Sh, E, bool), (A, T)>,
    /// The same, by their closed statements.
    pub closed: Map<(Sh, bool, E, Vec<u32>), (A, Vec<bool>, T)>,
    /// The locals of terms that were walked.
    locals: Map<E, Vec<E>>,
    /// The body, which stays.
    pub whole: Option<E>,
    /// The names for Unfold.
    pub unfolds: Vec<Vec<String>>,
}
impl Out {
    pub fn dag(&self, ts: &[A]) -> usize {
        let (mut seen, mut todo) = (Set::default(), ts.to_vec());
        while let Some(a) = todo.pop() { if a != NONE && seen.insert(a) { self.parts(self.n(a), |x| todo.push(x)); } }
        seen.len()
    }
}
impl Tr {
    pub fn weight(&self) -> usize { self.l.o.nodes.len() - self.l.split.gone }
    /// r proves p in the shape s, its check needs t, and the weight was 'from' before it was made. Gives the term and its needs.
    pub fn split(&mut self, r: A, e: E, p: E, s: Sh, t: T, from: usize) -> (A, T) {
        let (w, limit) = (self.weight() - from, NOW.get());
        if w < limit / 2 { if w < 100 { self.l.split.refused = 0 } return (r, t) }
        if limit == 0 || self.open.is_none() || !self.l.in_proof || self.l.dec.on || self.l.sites.frozen || w < self.l.split.refused * 3 / 2 || self.l.split.whole == Some(e) { return (r, t) }
        let size = self.l.o.dag(&[r]);
        if size < limit { self.l.split.refused = w; return (r, t) }
        self.make_lemma(r, e, p, s, t, from, size)
    }
    /// A long step between El and the shape s, where the item is being cut smaller: a lemma that all its uses share.
    pub fn long_step(&mut self, t: A, s: Sh, p: E, enc: bool) -> Option<A> {
        let limit = NOW.get();
        if limit == 0 || limit >= LIMIT || self.open.is_none() || self.l.split.whole.is_none() || !self.l.in_proof || self.l.dec.on || self.l.sites.frozen || self.l.split.inside == Some((s, p, enc)) { return None }
        if !matches!(self.shape(s), Shape::Ex(_) | Shape::Pi(..) | Shape::And(..) | Shape::Or(..) | Shape::Iff(..)) { return None }
        if let Some(&(f, tr)) = self.l.split.steps.get(&(s, p, enc)) { self.cx.push(tr); return Some(self.l.o.app(f, t)) }
        let form = self.form_ty(s, p);
        if (self.l.o.tree(form) as usize) < limit / 8 { return None }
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
        self.l.split.load += self.l.o.dag(&[form]);
        if self.l.split.load - load >= limit {
            let tr = self.cx.take(m);
            let (r, tr) = self.make_lemma(r, h, p, if enc { EL } else { s }, tr, from, usize::MAX);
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
    pub fn free_locals(&self, es: &[E]) -> Vec<E> {
        let (mut xs, mut todo, mut seen) = (vec![], es.to_vec(), Set::default());
        while let Some(e) = todo.pop() {
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            if let Some(ys) = self.l.split.locals.get(&e) { todo.extend(ys); continue }
            if let Local(_, t, _) = self.cx.n(e) { xs.push(e); todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
        }
        xs.sort_by_key(|&x| self.cx.level(x));
        xs
    }
    fn make_lemma(&mut self, r: A, e: E, p: E, s: Sh, t: T, from: usize, size: usize) -> (A, T) {
        let w = self.weight() - from;
        let own = self.free_locals(&[e]);
        let xs = self.free_locals(&[&own[..], &[p]].concat());
        if !matches!(self.cx.n(e), Local(..)) { self.l.split.locals.insert(e, own); }
        let (m, before) = (self.cx.mark(), self.l.o.nodes.len());
        let result = self.form_ty(s, p);
        let tys: Vec<A> = xs.iter().map(|&x| self.local_ty(x, false)).collect();
        let all = [&tys[..], &[result]].concat();
        if size != usize::MAX && self.l.o.dag(&all) * 2 > size { self.cx.drop_to(m); self.l.split.gone += self.l.o.nodes.len() - before; self.l.split.refused = w; return (r, t) }
        let m2 = self.cx.mark();
        self.cx.push(t);
        let r = self.wrap(r);
        let t = self.cx.take(m2);
        let codes = self.codes_in(&xs, &[&all[..], &[r]].concat());
        let mut bs = vec![];
        for (i, &x) in xs.iter().enumerate() {
            bs.push((self.v(x, false), tys[i]));
            if codes[i] { bs.push((self.v(x, true), self.local_ty(x, true))) }
        }
        let extra = self.cx.take(m);
        let mut ty = bs.iter().rev().fold(result, |b, &(v, a)| self.l.o.mk(AN::Pi(Mode::Explicit, v, a, b)));
        let (stated, mut needs) = (self.items_of(extra), self.items_of(t));
        let shut = self.line(&stated);
        if !shut.is_empty() { self.l.split.unfolds.push(shut); ty = self.l.o.mk(AN::Unfold(self.l.split.unfolds.len() as u32 - 1, ty)) }
        for i in stated { if !needs.contains(&i) { needs.push(i) } }
        let unfolding = self.line(&needs);
        let vs: Vec<V> = bs.iter().map(|b| b.0).collect();
        let body = self.l.o.lams(&vs, r);
        let item = self.l.item;
        let (name, levels) = (base::item_name(item, &format!("aux{}", self.l.aux.len() + 1)), self.levels_over(&xs));
        let f = self.l.o.global(&name, &levels.join(", "));
        self.l.aux.push(Slot { name, lean: String::new(), kind: "aux", levels, binders: vec![], result: ty, body: Body::Term(body), abbrev: false, instance: false, unfolding, mutual: 0 });
        self.l.split.gone += self.weight() - from;
        self.l.split.refused = 0;
        let args: Vec<A> = vs.iter().map(|&v| self.l.o.var(v)).collect();
        (self.l.o.apps(f, &args), extra)
    }
}
