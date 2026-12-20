// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds what is to be translated: all the items that the roots use, directly or not, in a fixed order.
//! An item is a constant, or its copy with some levels at Prop (level.rs). This step comes before the translation.
use crate::env::*;
use crate::level::*;
use crate::term::*;
use crate::util::*;
use std::sync::{Condvar, Mutex};

#[derive(Default)]
pub struct Closure {
    /// Each after what it uses.
    pub order: Vec<ItemId>,
    /// The items that each one uses.
    deps: Map<ItemId, Vec<ItemId>>,
}

/// The items that i uses, and those that come with it (for an inductive type, its block).
fn uses_of(cx: &mut Cx, i: ItemId, by_hand: bool) -> (Vec<ItemId>, Vec<ItemId>) {
    let (c, z) = item_mask(i);
    let d = decl(c);
    let ls = own_levels(cx, i);
    let (mut raws, mut with, mut own) = (vec![(d.ty, c)], vec![], vec![c]);
    match &d.kind {
        Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => if !by_hand { raws.push((*v, c)) },
        Kind::Ind(_) => {
            own = block(c);
            raws = own.iter().map(|&m| (decl(m).ty, m)).collect();
            with = own.iter().map(|&m| item(m, z)).collect();
        }
        _ => {}
    }
    let mut deps = Set::default();
    let mut seen = Set::default();
    for (e, m) in raws {
        for (k, l) in cx.uses(e, &decl(m).levels, &ls).0 {
            if own.contains(&k) || !seen.insert((k, l)) { continue }
            if let Ok(u) = attempt(|| resolve(cx, k, l)) { deps.insert(u.item); }
        }
    }
    (deps.into_iter().collect(), with)
}

/// by_hand(i) is true if the base has i, so that its value isn't followed. A use that fails to resolve is skipped.
pub fn closure_of(roots: &[ItemId], threads: usize, by_hand: &(dyn Fn(ItemId) -> bool + Sync)) -> Closure {
    struct Queue { todo: Vec<ItemId>, seen: Set<ItemId>, busy: usize, out: Closure }
    let seen: Set<ItemId> = roots.iter().copied().collect();
    let q = Mutex::new(Queue { todo: seen.iter().copied().collect(), seen, busy: 0, out: Closure::default() });
    let cv = Condvar::new();
    parallel(threads, threads, || (), |_, _| {
        let mut cx = Cx::default();
        loop {
            let batch = {
                let mut g = q.lock().unwrap();
                while g.todo.is_empty() && g.busy > 0 { g = cv.wait(g).unwrap() }
                if g.todo.is_empty() { cv.notify_all(); return }
                let n = g.todo.len();
                let at = n - (n / threads).clamp(1, 32);
                g.busy += 1;
                g.todo.split_off(at)
            };
            let mut done = vec![];
            for i in batch {
                if cx.nodes.len() > 4_000_000 { cx = Cx::default() }
                done.push((i, attempt(|| uses_of(&mut cx, i, by_hand(i))).unwrap_or_default()));
            }
            let mut g = q.lock().unwrap();
            for (i, (deps, with)) in done {
                for &k in deps.iter().chain(&with) { if g.seen.insert(k) { g.todo.push(k) } }
                g.out.deps.insert(i, deps);
            }
            g.busy -= 1;
            cv.notify_all();
        }
    });
    let mut out = q.into_inner().unwrap().out;
    // The dump's order, with each item after what it uses.
    let mut pos = vec![u32::MAX; env().names.len()];
    for (k, &c) in env().modules.iter().flat_map(|m| &m.decls).enumerate() { pos[c as usize] = k as u32 }
    let key = |i: &ItemId| { let (c, z) = item_mask(*i); (pos[c as usize], c, z) };
    for d in out.deps.values_mut() { d.sort_by_cached_key(key) }
    let mut all: Vec<ItemId> = out.deps.keys().copied().collect();
    all.sort_by_cached_key(key);
    let mut seen = Set::default();
    for r in all {
        if !seen.insert(r) { continue }
        let mut stack = vec![(r, 0)];
        while let Some((i, k)) = stack.pop() {
            match out.deps[&i].get(k) {
                Some(&d) => { stack.push((i, k + 1)); if seen.insert(d) { stack.push((d, 0)) } }
                None => out.order.push(i),
            }
        }
    }
    out
}
/// TR_THREADS, or the number of processors.
pub fn threads() -> usize { std::env::var("TR_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or_else(|| std::thread::available_parallelism().map_or(8, |n| n.get())) }
pub fn all_constants() -> Vec<Name> { env().modules.iter().flat_map(|m| m.decls.iter().copied()).collect() }
