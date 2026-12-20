// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The closure of items from roots.
use crate::env::*;
use crate::level::*;
use crate::term::*;
use crate::util::*;
use std::sync::{Condvar, Mutex};


/// What an item uses, and what comes with it (the rest of its block).
fn step(cx: &mut Cx, i: ItemId, shut: bool) -> (Vec<ItemId>, Vec<ItemId>) {
    let (c, z) = item_mask(i);
    let d = decl(c);
    let ls = own_levels(cx, i);
    let (mut raws, mut with, mut own) = (vec![(d.ty, c)], vec![], vec![c]);
    match &d.kind {
        Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => if !shut { raws.push((*v, c)) },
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
        for (k, l) in uses(cx, e, &decl(m).levels, &ls).0 {
            if own.contains(&k) || !seen.insert((k, l)) { continue }
            if let Ok(u) = attempt(|| resolve(cx, k, l)) { deps.insert(u.item); }
        }
    }
    (deps.into_iter().collect(), with)
}

/// The items that the roots reach, each after what it uses. shut: the item's value is not translated (the base has it by hand).
pub fn closure_of(roots: &[ItemId], threads: usize, shut: &(dyn Fn(ItemId) -> bool + Sync)) -> Vec<ItemId> {
    struct Q { todo: Vec<ItemId>, seen: Set<ItemId>, busy: usize, deps: Map<ItemId, Vec<ItemId>> }
    let seen: Set<ItemId> = roots.iter().copied().collect();
    let q = Mutex::new(Q { todo: seen.iter().copied().collect(), seen, busy: 0, deps: Map::default() });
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
                done.push((i, attempt(|| step(&mut cx, i, shut(i))).unwrap_or_default()));
            }
            let mut g = q.lock().unwrap();
            for (i, (deps, with)) in done {
                for &k in deps.iter().chain(&with) { if g.seen.insert(k) { g.todo.push(k) } }
                g.deps.insert(i, deps);
            }
            g.busy -= 1;
            cv.notify_all();
        }
    });
    let (mut deps, mut order) = (q.into_inner().unwrap().deps, vec![]);
    // The order: the dump's, with each item after what it uses.
    let mut pos = vec![u32::MAX; env().names.len()];
    for (k, &c) in env().modules.iter().flat_map(|m| &m.decls).enumerate() { pos[c as usize] = k as u32 }
    let key = |i: &ItemId| { let (c, z) = item_mask(*i); (pos[c as usize], c, z) };
    for d in deps.values_mut() { d.sort_by_cached_key(key) }
    let mut all: Vec<ItemId> = deps.keys().copied().collect();
    all.sort_by_cached_key(key);
    let mut seen = Set::default();
    for r in all {
        if !seen.insert(r) { continue }
        let mut stack = vec![(r, 0)];
        while let Some((i, k)) = stack.pop() {
            match deps[&i].get(k) {
                Some(&d) => { stack.push((i, k + 1)); if seen.insert(d) { stack.push((d, 0)) } }
                None => order.push(i),
            }
        }
    }
    order
}
pub fn threads() -> usize { std::env::var("TR_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or_else(|| std::thread::available_parallelism().map_or(8, |n| n.get())) }
pub fn all_constants() -> Vec<Name> { env().modules.iter().flat_map(|m| m.decls.iter().copied()).collect() }

