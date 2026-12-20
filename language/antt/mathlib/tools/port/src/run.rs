// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! tr run DUMP OUT BASE [-r ROOT,…] [-m MODULE-PREFIX,…] [-n FIRST-MODULES] [--show NAME]: the passes, and the drafts.
use crate::base;
use crate::decl::*;
use crate::env::*;
use crate::items;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::print;
use crate::table;
use crate::tr::*;
use crate::util::*;
use std::io::Write;
use std::sync::{Mutex, OnceLock};

fn scan_base(dir: &std::path::Path, module: &str, m: &mut Map<String, String>) {
    for e in std::fs::read_dir(dir).unwrap().flatten() {
        let (p, n) = (e.path(), e.file_name().to_string_lossy().to_string());
        if p.is_dir() { scan_base(&p, &format!("{module}.{n}"), m); continue }
        let Some(n) = n.strip_suffix(".antt") else { continue };
        let here = format!("{module}.{n}");
        for l in std::fs::read_to_string(&p).unwrap().lines() {
            let w: Vec<&str> = l.split_whitespace().collect();
            let Some(k) = w.iter().take(4).position(|&x| x == "pub") else { continue };
            if w[..k].iter().any(|x| !["instance", "pattern", "unfoldable", "abbrev", "axiom"].contains(x)) { continue }
            let name = match w.get(k + 1) { Some(&"from" | &"use" | &"mod") | None => continue, Some(&"data" | &"record" | &"ruleset") => w[k + 2], Some(x) => x };
            if base::open_module(&here) { m.insert(name.into(), here.clone()); }
        }
    }
}
/// The size of the item's value; 0 if it has none.
fn size(i: ItemId) -> usize { match decl(level::item_mask(i).0).kind { Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => env().size(v), _ => 0 } }
/// f on each of todo, in chunks that don't depend on the number of threads.
fn each(threads: usize, todo: &[ItemId], deep: bool, open: Option<&'static Set<ItemId>>, f: impl Fn(&mut Tr, usize) + Sync) {
    chunked(threads, todo.len(), |k| 500 + if deep { size(todo[k]) } else { 0 }, 15_000, || { let mut t = Tr::new(); t.open = open; t }, f)
}
/// The largest first, so that none is left for the end; the rest in order, for the caches.
fn by_size(todo: &mut Vec<ItemId>) {
    todo.sort_by_cached_key(|&i| std::cmp::Reverse(Some(size(i)).filter(|&s| s > 20_000)));
}
/// The names in a proof and on its unfolding line.
fn globals(o: &Out, b: A, s: &Slot) -> Vec<String> {
    let (mut r, mut seen, mut todo): (Set<String>, Set<A>, Vec<A>) = (s.unfolding.iter().cloned().collect(), Set::default(), vec![b]);
    while let Some(a) = todo.pop() {
        if a == NONE || !seen.insert(a) { continue }
        if let AN::Global(g, _) = o.n(a) { let g = o.text(g).trim_start_matches('\u{3}'); if !r.contains(g) && g != s.name && !matches!(g, "_" | "𝕀" | "𝔽") && !g.starts_with('\u{1}') { r.insert(g.into()); } }
        o.parts(o.n(a), |x| todo.push(x));
    }
    let mut r: Vec<String> = r.into_iter().collect();
    r.sort();
    r
}
fn module_of(i: ItemId) -> u32 { decl(level::item_mask(i).0).module }

/// The files: in each module every item after what it names.
fn files<'a>(order: &[ItemId], deps: &dyn Fn(ItemId) -> &'a Vec<ItemId>) -> Map<u32, Vec<ItemId>> {
    let (mut by_module, mut seen): (Map<u32, Vec<ItemId>>, Set<ItemId>) = Default::default();
    for &r in order {
        if !seen.insert(r) { continue }
        let mut stack = vec![(r, 0)];
        while let Some((i, k)) = stack.pop() {
            match deps(i).get(k) {
                Some(&d) => { stack.push((i, k + 1)); if module_of(d) == module_of(i) && seen.insert(d) { stack.push((d, 0)) } }
                None => by_module.entry(module_of(i)).or_default().push(i),
            }
        }
    }
    by_module
}
pub fn main(args: &[String]) {
    let t0 = std::time::Instant::now();
    let (out, based) = (&args[0], &args[1]);
    let opt = |k: &str| args.iter().position(|a| a == k).map(|i| args[i + 1].clone());
    base::load(&format!("{based}/NAMES.tsv"));
    level::load_base(&format!("{based}/NAMES.tsv"));
    crate::inst::load(based);
    crate::names::init(based);
    let _ = std::fs::create_dir_all(out);
    let _ = std::fs::write(format!("{out}/casts.tsv"), crate::names::names().casts());
    let _ = std::fs::write(format!("{out}/labels.tsv"), crate::names::moved_labels());
    crate::pretty::read_base(&[format!("{based}/src"), format!("{based}/notation")]);
    let mut fixed: Map<String, String> = Map::default();
    scan_base(std::path::Path::new(&format!("{based}/src")), "ml", &mut fixed);
    for n in ["Path", "Unit", "tt", "⊥", "¬◌", "∥◌∥₁", "𝕀", "_", "absurd", "IsProp", "IsSet", "∣◌∣₁", "squash₁"] { fixed.insert(n.into(), "Prim".into()); }
    for (n, m) in [("by_law", "Codes"), ("prf", "Prop"), ("Prf-out", "Prop"), ("≤_coded", "Notation"), ("<_coded", "Notation"), ("∣_coded", "Notation"), ("⊆_coded", "Notation"), ("⊂_coded", "Notation")] { fixed.insert(n.into(), format!("ml.Base.{m}")); }
    fixed.insert("◌≡◌".into(), "std.Path".into());
    for n in ["∀ᵖ", "∃ᵖ", "◌≡ᵖ◌", "◌∧ᵖ◌", "◌∨ᵖ◌", "◌↔ᵖ◌", "¬ᵖ◌", "⊤ᵖ", "⊥ᵖ"] { fixed.insert(n.into(), "ml.Base.Logic".into()); }
    for n in ["◌↔◌", "◌∨₁◌"] { fixed.insert(n.into(), "std.Logic".into()); }
    for (n, m) in crate::dec::FIXED { fixed.insert(n.to_string(), m.to_string()); }
    for c in items::all_constants() { for r in base::all(c) { if r.part != "fields" { fixed.insert(r.antt.clone(), r.module.clone()); } } }
    if !table::held() { for (m, ns) in crate::dec_arith::ADAPTER { for n in ns.split(' ') { fixed.insert(n.into(), format!("ml.SolverAdapter.{m}")); } } }
    let first: usize = opt("-n").map_or(usize::MAX, |n| n.parse().unwrap());
    let roots: Vec<ItemId> = if sigs::on() { sigs::roots() } else if let Some(r) = opt("-r").or(opt("--show")) { r.split(',').map(named).collect() } else {
        let ms = opt("-m");
        env().modules.iter().take(first).filter(|m| ms.as_ref().is_none_or(|p| p.split(',').any(|p| m.name.starts_with(p)))).flat_map(|m| m.decls.iter().copied()).filter(|&c| !crate::dec_arith::predicts(c)).filter(|c| !env().twinned.contains_key(c) && !incidental(*c) && (!support(*c) || decl(*c).proj.is_some())).collect()
    };
    // these are also written at Prop, though nothing may use them there
    let more = ["Trunc.mk", "Trunc.ind", "Trunc.induction_on", "Trunc.nonempty", "Squash.mk", "Squash.ind"].iter().filter_map(|s| find(s)).filter(|c| roots.contains(c)).map(|c| level::item(c, 1));
    let all = table::held() && opt("-r").is_none();
    let roots: Vec<ItemId> = if all { let mut v: Vec<ItemId> = table::kept().chain(sigs::roots()).collect(); v.sort(); v } else { roots.iter().copied().chain(more).collect() };
    let threads = items::threads();
    if table::on() { eprintln!("{} items in the library's table", table::items().len()) }
    let mut order = items::closure_of(&roots, threads, &base::valueless);
    eprintln!("{} items to translate ({:.1} s)", order.len(), t0.elapsed().as_secs_f64());
    let renew = |t: &mut Tr| if t.cx.nodes.len() > 20_000_000 { let o = t.open; *t = Tr::new(); t.open = o };

    let running: &'static Mutex<Map<ItemId, (std::time::Instant, &str)>> = Box::leak(Default::default());
    std::thread::spawn(move || loop {
        std::thread::sleep(std::time::Duration::from_secs(20));
        for (&i, s) in running.lock().unwrap().iter() { if s.0.elapsed().as_secs() > 15 { eprintln!("  running {} s: {} ({})", s.0.elapsed().as_secs(), level::show_item(i), s.1) } }
    });
    // Pass 1: what signatures and bodies need. Items that the translation names beyond the closure join it.
    let mut needs: Map<ItemId, (Vec<ItemId>, Vec<ItemId>)> = Map::default();
    let mut known: Set<ItemId> = order.iter().copied().collect();
    let mut todo = order.clone();
    let more = |used: Vec<ItemId>, known: &mut Set<ItemId>| -> Vec<ItemId> {
        let new: Vec<ItemId> = used.into_iter().filter(|i| !known.contains(i)).collect();
        if new.is_empty() { return new }
        items::closure_of(&new, threads, &base::valueless).into_iter().filter(|&i| known.insert(i)).collect()
    };
    let hard = Mutex::new(vec![]);
    let first_pass = |todo: &[ItemId], needs: &mut Map<ItemId, (Vec<ItemId>, Vec<ItemId>)>| -> Vec<ItemId> {
        let res = Mutex::new((vec![], Set::default()));
        each(threads, todo, false, None, |t, k| {
            renew(t);
            running.lock().unwrap().insert(todo[k], (std::time::Instant::now(), "needs"));
            let d = t.translate(todo[k], false);
            running.lock().unwrap().remove(&todo[k]);
            let mut g = res.lock().unwrap();
            g.0.push((todo[k], if table::has(todo[k]) { Default::default() } else { (d.sig_needs, d.data_needs) }));
            g.1.extend(t.l.used.iter().map(|u| u.0));
            if d.fail.is_some_and(|f| f.kind == "hard-data") && !table::has(todo[k]) { hard.lock().unwrap().push(level::item_mask(todo[k]).0) }
        });
        let (r, used) = res.into_inner().unwrap();
        needs.extend(r);
        used.into_iter().collect()
    };
    loop {
        while !todo.is_empty() {
            let used = first_pass(&todo, &mut needs);
            todo = more(used, &mut known);
            order.extend(&todo);
        }
        let new: Vec<Name> = std::mem::take(&mut *hard.lock().unwrap()).into_iter().filter(|&c| !crate::paths::repaired(c)).collect();
        if new.is_empty() { break }
        eprintln!("{} more are repaired", new.len());
        crate::paths::FOUND.write().unwrap().extend(new);
        let used = first_pass(&order, &mut needs);
        todo = more(used, &mut known);
        order.extend(&todo);
    }
    let _ = std::fs::create_dir_all(out);
    let _ = std::fs::write(format!("{out}/repaired.txt"), crate::paths::FOUND.read().unwrap().iter().map(|&c| format!("{}\n", show(c))).collect::<String>());
    // The client's definitions whose bodies need nothing that stays shut.
    if let Ok(p) = std::env::var("TR_OWN_OUT") {
        let mut own: Set<ItemId> = order.iter().copied().filter(|&i| { let d = decl(level::item_mask(i).0); !table::has(i) && !base::is_base(i) && matches!(d.kind, Kind::Def(..)) && d.red != Red::Irreducible }).collect();
        loop {
            let shut = |j: &ItemId| !own.contains(j) && base::row(*j, "main").map_or(table::open(*j) != Some(true), |r| r.open == "unfoldable");
            let out: Vec<ItemId> = own.iter().copied().filter(|i| needs[i].1.iter().any(shut)).collect();
            if out.is_empty() { break }
            for i in out { own.remove(&i); }
        }
        let mut v: Vec<&str> = order.iter().map(|&i| level::item_mask(i).0).filter(|c| own.contains(c)).map(show).collect();
        v.sort(); v.dedup();
        eprintln!("{} definitions may be open", v.len());
        return std::fs::write(p, v.join("\n") + "\n").unwrap();
    }
    let close = |needs: &Map<ItemId, (Vec<ItemId>, Vec<ItemId>)>, order: &[ItemId]| {
        let mut open: Set<ItemId> = Set::default();
        let mut stack: Vec<ItemId> = order.iter().copied().filter(|&i| open_by_mark(level::item_mask(i).0)).collect();
        let marked = stack.len();
        stack.extend(needs.values().flat_map(|n| &n.0));
        // OPEN.txt: what all of Mathlib opens, so that what is open doesn't depend on the roots
        let list = std::fs::read_to_string(format!("{based}/OPEN.txt")).unwrap_or_default();
        let list: Set<&str> = list.lines().collect();
        // the fields of a derived instance, so that it meets the instance that it was derived from
        stack.extend(order.iter().filter(|&&i| { let s = show(level::item_mask(i).0); list.contains(s) || crate::derive::element(level::item_mask(i).0) || s.rsplit('.').next().unwrap().starts_with("_aux_") }));
        stack.extend(order.iter().filter(|&&i| env().own_open.contains(&level::item_mask(i).0)));
        let mut left: Set<ItemId> = Set::default();
        if table::on() { stack.retain(|&i| !table::has(i)); stack.extend(needs.values().flat_map(|n| &n.0)); stack.extend(order.iter().filter(|&&i| table::open(i) == Some(true))) }
        while let Some(i) = stack.pop() { if table::open(i) == Some(true) { open.insert(i); } else if table::has(i) || sealed(level::item_mask(i).0) { left.insert(i); } else if open.insert(i) { if let Some(n) = needs.get(&i) { stack.extend(&n.1) } } }
        if !left.is_empty() {
            let has = |v: &[ItemId]| v.iter().filter(|x| left.contains(x)).map(|&x| level::show_item(x)).collect::<Vec<_>>().join(",");
            let rows: Vec<String> = order.iter().filter_map(|i| { let n = needs.get(i)?; let (a, b) = (has(&n.0), if open.contains(i) { has(&n.1) } else { String::new() }); (!a.is_empty() || !b.is_empty()).then(|| format!("{}\t{a}\t{b}\n", level::show_item(*i))) }).collect();
            eprintln!("{} items need a sealed definition", rows.len());
            let _ = std::fs::create_dir_all(out);
            std::fs::write(format!("{out}/unsealed.tsv"), rows.concat()).unwrap();
        }
        eprintln!("{} items, {} unfold everywhere ({marked} by Lean's attributes) ({:.1} s)", order.len(), open.len(), t0.elapsed().as_secs_f64());
        &*Box::leak(Box::new(open))
    };
    let mut open: &'static Set<ItemId> = close(&needs, &order);
    crate::names::CLOSED.store(true, std::sync::atomic::Ordering::Relaxed);
    crate::note::init(open);
    crate::names::CLOSED.store(false, std::sync::atomic::Ordering::Relaxed);
    if let Ok(p) = std::env::var("TR_OPEN_OUT") {
        let mut v: Vec<&str> = open.iter().map(|&i| level::item_mask(i).0).filter(|&c| !open_by_mark(c)).map(show).collect();
        v.sort(); v.dedup();
        return std::fs::write(p, v.join("\n") + "\n").unwrap();
    }
    crate::kernel::set_open(open.iter().map(|&i| level::item_mask(i).0));

    // Pass 2: the text.
    #[derive(Default)]
    struct Text { unit: Mutex<Option<(crate::trim::Unit, Vec<(ItemId, &'static str)>)>>, lines: Vec<String>, names: Vec<String>, declared: Vec<String>, deps: Vec<ItemId>, /// the items of which it names what the library lacks
        lacking: Vec<ItemId>, extra: Vec<ItemId>, fail: Option<Fail>, micros: u64 }
    let mut texts: Map<ItemId, Text> = Map::default();
    let show_only = opt("--show");
    // TR_EXACT: no readable text beside the exact one
    let exact = std::env::var_os("TR_EXACT").is_some();
    // The client's exact text waits until all is translated (trim.rs).
    let waits = crate::cases::on() && !table::held();
    // deep: proofs are translated. With TR_NOPROOF they aren't printed, but still say what they name.
    let proofs = std::env::var_os("TR_NOPROOF").is_none();
    let one_item = |t: &mut Tr, i: ItemId, deep: bool| -> Text {
            // The names of binders are those that were met first, so a readable text begins afresh.
            if !exact { let (o, s) = (t.open, std::mem::take(&mut t.shapes)); *t = Tr::new(); (t.open, t.shapes) = (o, s) } else { renew(t) }
            let start = std::time::Instant::now();
            running.lock().unwrap().insert(i, (start, "term"));
            clock(true);
            crate::dec::IDLE.set(exact);
            let mut d = crate::split::translate(t, i, deep);
            clock(true);
            running.lock().unwrap().insert(i, (start, "print"));
            let c = level::item_mask(i).0;
            let mut here: Map<String, String> = Map::default();
            let own = crate::names::module_of(i);
            for &(u, part) in &t.l.used { if base::row(u, part).is_some() { continue } here.insert(base::item_name(u, part), crate::names::module_of(u)); }
            let unfolds = t.l.split.unfolds.clone();
            let none = |k: u32| unfolds[k as usize].clone();
            let opts = print::Opts::new(&none);
            d.slots.retain(|s| !table::present(&s.name));
            if table::on() {
                // lemmas that nothing names
                let parts = |s: &Slot| { let mut v: Vec<A> = s.binders.iter().map(|b| b.ty).chain([s.result]).collect(); match &s.body { Body::Term(b) => v.push(*b), Body::Record(f) => v.extend(f.iter().map(|x| x.2)), Body::Data { ctors, .. } => v.extend(ctors.iter().map(|x| x.1)), _ => {} } v };
                let mut named: Set<String> = Set::default();
                let stays = |s: &Slot| s.kind != "aux" || !exact && crate::names::names().is_found(&s.name);
                for s in d.slots.iter().rev() { if stays(s) || named.contains(&s.name) { for a in parts(s) { named.extend(globals(&t.l.o, a, s)) } } }
                d.slots.retain(|s| stays(s) || named.contains(&s.name));
            }
            t.begin_types();
            if waits {
                d.slots.retain(|s| s.kind != "data" || base::twin_home(&s.name).is_none());
                let steps = t.cx.k.steps;
                for s in &mut d.slots { *s = t.with_types(s) }
                let parts = |s: &Slot| { let mut v: Vec<A> = s.binders.iter().map(|b| b.ty).chain([s.result]).collect(); match &s.body { Body::Term(b) => v.push(*b), Body::Record(f) => v.extend(f.iter().map(|x| x.2)), Body::Data { ctors, .. } => v.extend(ctors.iter().map(|x| x.1)), _ => {} } v };
                let written: Set<String> = d.slots.iter().flat_map(|s| parts(s).into_iter().flat_map(|a| globals(&t.l.o, a, s)).collect::<Vec<_>>()).chain(unfolds.iter().flatten().cloned()).collect();
                t.types_use(written.iter());
                let lacking = t.l.used.iter().filter(|u| !base::is_base(u.0) && { let n = base::item_name(u.0, u.1); written.contains(&n) && !table::present(&n) }).map(|u| u.0).collect();
                let mut deps: Vec<ItemId> = t.l.used.iter().map(|u| u.0).filter(|&u| u != i).collect();
                deps.sort(); deps.dedup();
                let mut u = crate::trim::Unit { o: std::mem::take(&mut t.l.o), slots: std::mem::take(&mut d.slots), unfolds: unfolds.clone(), steps };
                u.rebuild(&Map::default());
                clock(false);
                running.lock().unwrap().remove(&i);
                return Text { unit: Mutex::new(Some((u, t.l.used.iter().copied().collect()))), deps, lacking, extra: d.extra_needs, fail: d.fail, micros: start.elapsed().as_micros() as u64, ..Default::default() };
            }
            let of = |n: &str| if table::present(n) { "ml.@lib".to_string() } else { base::twin_home(n).map(String::from).or_else(|| here.get(n).or(fixed.get(n)).cloned()).or_else(|| crate::names::names().home(n)).unwrap_or(own.clone()) };
            let range = decl(c).range.unwrap_or((0, 0));
            let (mut declared, mut written): (Vec<String>, Set<String>) = Default::default();
            let (mut lines, mut names) = (vec![], vec![]);
            let (mut named, mut holes): (Map<String, Vec<String>>, Set<String>) = Default::default();
            for s in &d.slots { if s.kind == "aux" { crate::pretty::register(&t.l.o, s) } }
            if !proofs { for s in &mut d.slots { if let (Body::Term(b), "thm" | "aux", 0) = (&s.body, s.kind, s.mutual) { holes.insert(s.name.clone()); named.insert(s.name.clone(), globals(&t.l.o, *b, s)); (s.body, s.kind) = (Body::Hole, "thm"); s.unfolding.clear() } } }
            d.slots.retain(|s| s.kind != "data" || base::twin_home(&s.name).is_none());
            // the exact text of the lemmas that split.rs has cut out of the proof
            let (mut k2, mut cut) = (0, 0);
            while k2 < d.slots.len() {
                let g = d.slots[k2].mutual;
                let n = if g == 0 { 1 } else { d.slots[k2..].iter().take_while(|s| s.mutual == g).count() };
                if exact { d.slots[k2] = t.with_types(&d.slots[k2]) }
                let one = |ss: &[Slot]| attempt(|| if g == 0 { print::emit(&t.l.o, &ss[0], &opts) } else { print::emit_mutual(&t.l.o, &ss.iter().collect::<Vec<_>>(), &opts) });
                let e = one(&d.slots[k2..k2 + n]).or_else(|f| { d.fail = Some(f); d.slots[k2].body = Body::Hole; d.slots[k2].abbrev = false; one(&d.slots[k2..k2 + n]) });
                if let Ok(mut e) = e {
                    if let Some(u) = named.remove(&e.name) { e.term_uses = u }
                    t.types_use(e.uses.iter().chain(&e.term_uses));
                    names.push(e.name.clone());
                    if table::on() { written.extend(e.uses.iter().chain(&e.term_uses).filter(|n| !table::present(n)).cloned()) }
                    declared.push(e.name.clone()); declared.extend(e.names.iter().filter(|n| **n != e.name).cloned());
                    if show_only.as_deref() == Some(show(c)) { println!("{}\n{}{}\n", e.sig, e.body, e.term) }
                    let piece = d.slots[k2].kind == "aux" && d.slots[k2].binders.is_empty() && !t.l.rterms.contains_key(&e.name);
                    let with_cut = e.term.len() + if d.slots[k2].kind == "thm" && !e.lean.is_empty() { cut } else { 0 };
                    if piece { cut += e.sig.len() + e.term.len() }
                    let mut more = String::new();
                    if g == 0 && !exact {
                        let mut s = d.slots[k2].clone();
                        if let (Some(&r), false) = (t.l.rterms.get(&s.name), holes.contains(&s.name)) { s.body = Body::Term(r); t.rline(&mut s); s.unfolding.sort() }
                        crate::rec::before(t, &mut s);
                        let from = s;
                        let mut s = crate::note::readable(t, &from);
                        if let (Some(l), true) = (crate::note::fixity_line(&s.name), crate::note::row(c).is_some()) { more.push_str(",\"pre\":"); print::quote(&l, &mut more) }
                        let length = |r: &Result<(print::Emitted, String), Fail>| r.as_ref().map_or(usize::MAX, |a| a.0.term.len() + crate::dec_arith::helpers(&a.0.term_uses));
                        let mut best = crate::pretty::fields(&mut t.l.o, &s, &none, &of);
                        // A form that stands where antt refuses it gives way to its lemma.
                        while { let (n, r) = (t.l.rec.banned.len(), std::mem::take(&mut t.l.o.refused)); t.l.rec.banned.extend(r); t.l.rec.banned.len() > n } {
                            s = crate::note::readable(t, &from);
                            best = crate::pretty::fields(&mut t.l.o, &s, &none, &of);
                        }
                        if matches!(d.slots[k2].body, Body::Term(_)) && t.l.rterms.contains_key(&s.name) {
                            for (r, l) in t.l.ralts.remove(&s.name).unwrap_or_default() {
                                let mut s = d.slots[k2].clone();
                                t.l.rlines.insert(s.name.clone(), l);
                                s.body = Body::Term(r); t.rline(&mut s); s.unfolding.sort();
                                crate::rec::before(t, &mut s);
                                let s = crate::note::readable(t, &s);
                                let other = crate::pretty::fields(&mut t.l.o, &s, &none, &of);
                                if length(&other) < length(&best) { best = other }
                            }
                        }
                        // A decompiled proof that is longer than the exact one gives way to the exact one in notation, if that is shorter.
                        if t.l.rterms.contains_key(&s.name) && !e.term.is_empty() && best.as_ref().map_or(true, |r| r.0.term.len() > with_cut) {
                            let mut s = d.slots[k2].clone();
                            crate::rec::before(t, &mut s);
                            let s = crate::note::readable(t, &s);
                            let other = crate::pretty::fields(&mut t.l.o, &s, &none, &of);
                            if length(&other) < length(&best) { best = other }
                        }
                        // And without notation, where that spoils the sharing.
                        if !e.term.is_empty() && best.as_ref().map_or(true, |r| r.0.term.len() > with_cut) {
                            let bare = Slot { body: d.slots[k2].body.clone(), unfolding: d.slots[k2].unfolding.clone(), ..s.clone() };
                            let other = crate::pretty::fields(&mut t.l.o, &bare, &none, &of);
                            if length(&other) < length(&best) { best = other }
                        }
                        if best.is_err() && !e.term.is_empty() { best = crate::pretty::fields(&mut t.l.o, &Slot { body: Body::Hole, kind: "thm", unfolding: vec![], ..s.clone() }, &none, &of) }
                        match best {
                            Ok((r, m)) => { if show_only.as_deref() == Some(show(c)) { println!("{}\n{}{}\n", r.sig, r.body, r.term) } more.push_str(&m) }
                            Err(f) => eprintln!("readable {}: {} {}", s.name, f.kind, f.msg),
                        }
                    }
                    lines.push(print::json(&e, range, &of, &more))
                }
                k2 += n;
            }
            clock(false);
            running.lock().unwrap().remove(&i);
            let bytes: usize = lines.iter().map(|l: &String| l.len()).sum();
            if bytes > 1_500_000 { eprintln!("  large: {} {bytes} bytes, {} Lean nodes, {} AnTT nodes, {} variables", level::show_item(i), match decl(c).kind { Kind::Thm(v) | Kind::Def(v, _) => env().size(v), _ => 0 }, t.l.o.nodes.len(), t.l.o.vars.len()) }
            let lacking = t.l.used.iter().filter(|u| table::on() && !base::is_base(u.0) && written.contains(&base::item_name(u.0, u.1))).map(|u| u.0).collect();
            let mut deps: Vec<ItemId> = t.l.used.iter().map(|u| u.0).filter(|&u| u != i).collect();
            deps.sort(); deps.dedup();
            Text { unit: Default::default(), lines, names, declared, deps, lacking, extra: d.extra_needs, fail: d.fail, micros: start.elapsed().as_micros() as u64 }
    };
    // What fails outside the translation goes without its proof, or is a failure of the item alone.
    let safe = |t: &mut Tr, i: ItemId| -> Text {
        attempt(|| one_item(t, i, true)).or_else(|f| { eprintln!("item {}: {} {}", level::show_item(i), f.kind, f.msg); attempt(|| one_item(t, i, false)).map(|mut x| { x.fail = Some(f); x }) })
            .unwrap_or_else(|f| Text { fail: Some(f), ..Default::default() })
    };
    todo = order.clone();
    let mut wanted: Set<ItemId> = if !table::held() || all { roots.iter().copied().collect() } else {
        items::closure_of(&roots, threads, &|i| base::is_base(i) || matches!(decl(level::item_mask(i).0).kind, Kind::Thm(_))).into_iter().filter(|&i| table::has(i)).collect()
    };
    let mut registered: Set<ItemId> = Set::default();
    while !todo.is_empty() {
        if table::on() {
            let new: Vec<ItemId> = order.iter().copied().filter(|&i| registered.insert(i)).collect();
            each(threads, &new, false, Some(open), |t, k| { renew(t); let d = t.translate(new[k], false); for s in &d.slots { crate::pretty::register(&t.l.o, s) } });
            if !table::held() { wanted.extend(order.iter().filter(|&&i| !table::has(i) && !table::library_module(module_of(i)))) }
            todo.retain(|i| wanted.contains(i));
        }
        by_size(&mut todo);
        if !table::on() {
            each(threads, &todo, false, Some(open), |t, k| { renew(t); running.lock().unwrap().insert(todo[k], (std::time::Instant::now(), "register")); clock(true); let d = t.translate(todo[k], false); for s in &d.slots { clock_for(5); if let Err(f) = attempt(|| crate::pretty::register(&t.l.o, s)) { eprintln!("register {}: {} {}", s.name, f.kind, f.msg) } } clock(false); running.lock().unwrap().remove(&todo[k]); });
        }
        crate::pretty::REGISTERED.store(true, std::sync::atomic::Ordering::Relaxed);
        if !table::on() { *crate::stated::KNOWN.write().unwrap() = Some(order.iter().copied().collect()) }
        let res: Vec<OnceLock<Text>> = todo.iter().map(|_| OnceLock::new()).collect();
        each(threads, &todo, true, Some(open), |t, k| { let _ = res[k].set(safe(t, todo[k])); });
        let (mut used, mut lacking): (Set<ItemId>, Set<ItemId>) = Default::default();
        for (k, r) in res.into_iter().enumerate() { let r = r.into_inner().unwrap(); used.extend(&r.deps); lacking.extend(&r.lacking); needs.entry(todo[k]).or_default().0.extend(&r.extra); texts.insert(todo[k], r); }
        todo = more(used.into_iter().collect(), &mut known);
        let mut fresh = todo.clone();
        while !fresh.is_empty() { let used = first_pass(&fresh, &mut needs); fresh = more(used, &mut known); todo.extend(&fresh) }
        order.extend(&todo);
        // A name that has become open does no harm on an unfolding line, so only its own text is made again.
        let again = close(&needs, &order);
        todo.extend(order.iter().filter(|i| texts.contains_key(i) && again.contains(i) && !open.contains(i)));
        open = again;
        let mut lacking: Vec<ItemId> = lacking.into_iter().filter(|&i| wanted.insert(i)).collect();
        lacking.sort();
        for i in lacking { if !todo.contains(&i) { todo.push(i) } }
    }
    if table::on() { order.retain(|i| texts.contains_key(i)); let have: Set<ItemId> = order.iter().copied().collect(); for t in texts.values_mut() { t.deps.retain(|d| have.contains(d)) } }
    let mut closed: Vec<String> = vec![];
    if waits {
        use crate::trim::*;
        /// A proof takes long if it has more nodes than this, or if its item took more steps to translate.
        const LARGE: usize = 3000;
        const DEAR: u64 = 300_000;
        let (mut all, mut seen): (Vec<ItemId>, Set<ItemId>) = Default::default();
        for &r in &order {
            if !seen.insert(r) { continue }
            let mut stack = vec![(r, 0)];
            while let Some((i, k)) = stack.pop() { match texts[&i].deps.get(k) { Some(&d) => { stack.push((i, k + 1)); if seen.insert(d) { stack.push((d, 0)) } } None => all.push(i) } }
        }
        all.retain(|i| texts[i].unit.lock().unwrap().is_some());
        let mut units: Vec<_> = all.iter().map(|i| Mutex::new(texts[i].unit.lock().unwrap().take().unwrap())).collect();
        let shown = |i: ItemId| roots.contains(&i) || show(level::item_mask(i).0) == "Bridge.model";
        // A name that became open after its user was translated leaves the unfolding line.
        let free: Set<String> = units.iter_mut().flat_map(|u| u.get_mut().unwrap().0.slots.iter().filter(|s| s.abbrev && s.unfolding.is_empty()).map(|s| s.name.clone())).collect();
        let mut dropped = Dropped::default();
        for (k, u) in units.iter_mut().enumerate() {
            let u = &mut u.get_mut().unwrap().0;
            for l in u.slots.iter_mut().map(|s| &mut s.unfolding).chain(&mut u.unfolds) { l.retain(|x| !free.contains(x)) }
            u.analyze(&mut dropped, shown(all[k]));
        }
        parallel(threads, all.len(), || (), |_, k| units[k].lock().unwrap().0.rebuild(&dropped));
        let units: Vec<_> = units.into_iter().map(|u| u.into_inner().unwrap()).collect();
        // A proof that Lean took out of a definition goes back, if it has one call, whose arguments are distinct variables.
        let slots: Vec<(usize, usize)> = units.iter().enumerate().flat_map(|(k, u)| (0..u.0.slots.len()).map(move |j| (k, j))).collect();
        let slot = |s: u32| { let (k, j) = slots[s as usize]; &units[k].0.slots[j] };
        let ids: Map<&str, u32> = (0..slots.len() as u32).map(|s| (&*slot(s).name, s)).collect();
        let steps: Set<&str> = fixed.iter().filter(|x| ["Aliases", "Cases", "Short", "Lemmas", "Explicit"].iter().any(|m| x.1.ends_with(m)) && !x.0.ends_with('ᵖ') && !x.0.contains("coded") && x.0 != "U-mk").map(|x| &**x.0).collect();
        let proves = |x: &str| ids.get(x).map_or(steps.contains(x), |&s| matches!(slot(s).kind, "thm" | "aux"));
        let calls: Vec<OnceLock<Vec<(u32, u32, String, usize)>>> = all.iter().map(|_| OnceLock::new()).collect();
        parallel(threads, all.len(), || (), |_, k| { let _ = calls[k].set(units[k].0.calls(&|_| true, &|x| ids.get(x).copied(), &proves)); });
        // Of the theorems, only those that the roots, a definition or an instance need are written.
        let (mut named, mut live): (Map<(usize, usize), Vec<u32>>, _) = (Map::default(), vec![false; slots.len()]);
        for (k, c) in calls.iter().enumerate() { for x in c.get().unwrap() { named.entry((k, x.3)).or_default().push(x.0) } }
        let mut todo: Vec<u32> = (0..slots.len() as u32).filter(|&s| !matches!(slot(s).kind, "thm" | "aux") || slot(s).instance || shown(all[slots[s as usize].0]) && !slot(s).lean.is_empty()).collect();
        while let Some(s) = todo.pop() { if !std::mem::replace(&mut live[s as usize], true) { todo.extend(named.get(&slots[s as usize]).into_iter().flatten()) } }
        let (mut count, mut from) = (vec![0u32; slots.len()], Map::default());
        for (k, c) in calls.iter().enumerate() { for x in c.get().unwrap() { if live[ids[&*units[k].0.slots[x.3].name] as usize] { count[x.0 as usize] += 1; from.insert(x.0, (k, x)); } } }
        let (mut moved, mut more, mut grown): (Map<&str, (usize, usize)>, Map<usize, Vec<usize>>, Map<(usize, usize), usize>) = Default::default();
        for (id, &(k, j)) in slots.iter().enumerate() {
            let (c, s, u) = (level::item_mask(all[k]).0, slot(id as u32), &units[k].0);
            if count[id] != 1 || !show(c).rsplit('.').next().unwrap().starts_with("_proof_") || decl(c).range.is_some() { continue }
            let (user, call) = from[&(id as u32)];
            if call.1 as usize != s.binders.len() || call.2.split(", ").any(|l| l.contains(' ') || l.starts_with(|c: char| c.is_ascii_digit())) { continue }
            let Some(size) = u.movable(j).map(|x| x + grown.get(&(k, j)).unwrap_or(&0)) else { continue };
            let (room, own) = (grown.entry((user, call.3)).or_default(), units[user].0.size(call.3));
            if size > LARGE || u.steps > DEAR || *room + size + own > if units[user].0.slots[call.3].kind == "thm" && own <= LARGE { LARGE } else { 4 * LARGE } { continue }
            *room += size;
            let inner = more.get(&k).cloned().unwrap_or_default();
            moved.insert(&s.name, (k, j)); more.entry(user).or_default().extend([&[k], &inner[..]].concat());
        }
        eprintln!("{} declarations lose unused codes, {} auxiliary proofs replace their one call, {} theorems aren't needed ({:.1} s)", dropped.len(), moved.len(), live.iter().filter(|&&x| !x).count(), t0.elapsed().as_secs_f64());
        // The slots that are written, with the names in them.
        let made: Vec<OnceLock<Option<Unit>>> = all.iter().map(|_| OnceLock::new()).collect();
        parallel(threads, all.len(), || (), |_, k| { let _ = made[k].set(more.get(&k).map(|_| units[k].0.with_bodies(&|x| moved.get(x).map(|&(k, j)| (&units[k].0, j))))); });
        let heres: Vec<Vec<(ItemId, &str)>> = (0..all.len()).map(|k| units[k].1.iter().chain(more.get(&k).iter().flat_map(|m| m.iter().flat_map(|&j| &units[j].1))).copied().collect()).collect();
        let owner: Map<String, ItemId> = slots.iter().enumerate().filter(|&(s, _)| live[s] && !moved.contains_key(&*slot(s as u32).name)).flat_map(|(s, &(k, _))| {
            let (s, i) = (slot(s as u32), all[k]);
            [s.name.clone()].into_iter().chain(match &s.body { Body::Data { ctors, .. } => ctors.iter().map(|c| c.0.clone()).collect(), _ => vec![] }).map(move |n| (n, i))
        }).collect();
        let _ = print::PLAIN.set(slots.iter().map(|&(k, j)| (all[k], &units[k].0.slots[j])).filter(|x| x.1.kind == "thm" && !x.1.instance && x.1.mutual == 0 && !shown(x.0)).map(|x| x.1.name.clone()).collect());
        drop((moved, ids));
        let units: Vec<Mutex<Unit>> = units.into_iter().zip(made).map(|(u, m)| { let mut u = m.into_inner().unwrap().unwrap_or(u.0); u.slots.retain(|s| owner.contains_key(&s.name)); Mutex::new(u) }).collect();
        // Closed terms that stand in many slots get names.
        let (mut entries, mut defined, least): (_, Vec<_>, _);
        (entries, least) = (crate::closed::Entries::default(), crate::closed::PLACES);
        {
            // for each term: in how many slots, and the smallest item that has it
            let tally = |stop: &(dyn Fn(u64) -> bool + Sync)| {
                let sum: Mutex<Map<u64, (u32, (usize, usize))>> = Default::default();
                parallel(threads, all.len(), || (), |_, k| {
                    let (xs, size) = { let u = units[k].lock().unwrap(); (crate::closed::found(&u, stop), u.o.nodes.len()) };
                    let mut g = sum.lock().unwrap();
                    for x in xs { let e = g.entry(x).or_insert((0, (size, k))); *e = (e.0 + 1, e.1.min((size, k))) }
                });
                sum.into_inner().unwrap()
            };
            let mut set = tally(&|_| false);
            set.retain(|_, e| e.0 >= least);
            for _ in 0..2 { let hits = tally(&|x| set.contains_key(&x)); set.retain(|x, _| hits.get(x).is_some_and(|e| e.0 * 2 >= least)) }
            let from: Vec<usize> = set.values().map(|e| e.1.1).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
            let (items, res): (Vec<ItemId>, Vec<OnceLock<_>>) = (from.iter().map(|&k| all[k]).collect(), from.iter().map(|_| OnceLock::new()).collect());
            each(threads, &items, true, Some(open), |t, k| {
                renew(t);
                crate::dec::IDLE.set(true);
                crate::split::translate(t, items[k], true);
                let slots = t.closed_slots();
                let mut u = Unit { o: std::mem::take(&mut t.l.o), slots, unfolds: vec![], steps: 0 };
                u.rebuild(&dropped);
                let (sh, mut seen) = (crate::closed::shapes(&u.o), Set::default());
                let hash = |s: &Slot| if let Body::Term(b) = s.body { sh[b as usize].0 } else { 0 };
                u.slots.retain(|s| set.get(&hash(s)).is_some_and(|e| e.1.1 == from[k]) && seen.insert(hash(s)));
                let xs: Vec<u64> = u.slots.iter().map(hash).collect();
                for (s, &x) in u.slots.iter_mut().zip(&xs) { s.name = crate::closed::name(x) }
                let _ = res[k].set((items[k], u, xs, t.l.used.iter().copied().collect::<Vec<_>>()));
            });
            let place: Map<ItemId, (u32, usize)> = files(&order, &|i| &texts[&i].deps).iter().flat_map(|(&m, is)| is.iter().enumerate().map(move |(k, &i)| (i, (m, k)))).collect();
            defined = res.into_iter().map(|x| x.into_inner().unwrap()).collect();
            for (_, u, xs, _) in &mut defined {
                for (k, &x) in xs.iter().enumerate() {
                    let Some(names) = u.settle(k) else { continue };
                    let after = names.iter().filter_map(|g| owner.get(g)).copied().max_by_key(|i| place[i]);
                    let (s, Body::Term(b)) = (&u.slots[k], &u.slots[k].body) else { unreachable!() };
                    let at_hand = |g: &String| owner.get(g).map_or_else(|| table::present(g) || fixed.contains_key(g) || base::twin_home(g).is_some(), |i| after.is_some_and(|a| place[i] <= place[&a]));
                    if globals(&u.o, *b, s).iter().chain(&globals(&u.o, s.result, s)).all(at_hand) { entries.add(x, crate::closed::Entry { levels: s.levels.join(", "), after }, &u.o, *b) }
                }
            }
            eprintln!("{} closed terms repeat, {} get names ({:.1} s)", set.len(), entries.by_hash.len(), t0.elapsed().as_secs_f64());
        }
        let homes: Map<String, String> = entries.by_hash.iter().map(|(&x, e)| (crate::closed::name(x), e.after.map_or("ml.Closed".into(), crate::names::module_of))).collect();
        let emit = |i: ItemId, u: &mut Unit, used: &[(ItemId, &'static str)]| {
            let (c, own) = (level::item_mask(i).0, crate::names::module_of(i));
            let here: Map<String, String> = used.iter().filter(|u| base::row(u.0, u.1).is_none()).map(|u| (base::item_name(u.0, u.1), crate::names::module_of(u.0))).collect();
            let of = |n: &str| if table::present(n) { "ml.@lib".to_string() } else { base::twin_home(n).map(String::from).or_else(|| here.get(n).or(fixed.get(n)).or(homes.get(n)).cloned()).or_else(|| crate::names::names().home(n)).unwrap_or(own.clone()) };
            let (o, ss, unfolds) = (&u.o, &mut u.slots, &u.unfolds);
            let none = |k: u32| unfolds[k as usize].clone();
            let opts = print::Opts::new(&none);
            // A theorem that is shut is three items for antt's kernel, each with the statement; one that is open is one.
            for s in ss.iter_mut() { if let (Body::Term(b), "thm" | "aux" | "opaque", true) = (&s.body, s.kind, s.unfolding.is_empty() && s.mutual == 0 && !s.instance && !shown(i)) { s.abbrev |= u.steps <= DEAR && o.dag_size(&[*b]) <= LARGE } }
            let (mut lines, mut names, mut fail, mut j) = (vec![], vec![], None, 0);
            while j < ss.len() {
                let g = ss[j].mutual;
                let n = if g == 0 { 1 } else { ss[j..].iter().take_while(|s| s.mutual == g).count() };
                let one = |ss: &[Slot]| attempt(|| if g == 0 { print::emit(o, &ss[0], &opts) } else { print::emit_mutual(o, &ss.iter().collect::<Vec<_>>(), &opts) });
                let e = one(&ss[j..j + n]).or_else(|f| { fail = Some(f); ss[j].body = Body::Hole; ss[j].abbrev = false; one(&ss[j..j + n]) });
                if let Ok(e) = e { names.push(e.name.clone()); lines.push(print::json(&e, decl(c).range.unwrap_or((0, 0)), &of, "")) }
                j += n;
            }
            (lines, names, fail)
        };
        let res: Vec<OnceLock<(Vec<String>, Vec<String>, Option<Fail>)>> = all.iter().map(|_| OnceLock::new()).collect();
        parallel(threads, all.len(), || (), |_, k| {
            let mut u = units[k].lock().unwrap();
            if !entries.by_hash.is_empty() && !shown(all[k]) { u.name_closed(&entries, all[k]) }
            let _ = res[k].set(emit(all[k], &mut u, &heres[k]));
        });
        for (k, r) in res.into_iter().enumerate() { let (r, t) = (r.into_inner().unwrap(), texts.get_mut(&all[k]).unwrap()); (t.lines, t.names) = (r.0, r.1); if r.2.is_some() { t.fail = r.2 } }
        let mut lines = vec![];
        for (i, mut u, xs, used) in defined {
            u.name_closed(&entries, ItemId::MAX);
            for (x, l) in xs.iter().zip(emit(i, &mut u, &used).0) { if let Some(e) = entries.by_hash.get(x) { lines.push((*x, e.after, l)) } }
        }
        lines.sort();
        let at: Map<String, usize> = lines.iter().enumerate().map(|(k, m)| (crate::closed::name(m.0), k)).collect();
        let mut done = vec![false; lines.len()];
        for k in 0..lines.len() {
            let mut stack = vec![(k, false)];
            while let Some((k, ready)) = stack.pop() {
                if ready { match lines[k].1 { Some(i) => &mut texts.get_mut(&i).unwrap().lines, None => &mut closed }.push(lines[k].2.clone()); continue }
                if std::mem::replace(&mut done[k], true) { continue }
                stack.push((k, true));
                stack.extend(lines[k].2.match_indices("closed-").filter_map(|(i, _)| at.get(lines[k].2.get(i..i + 19)?)).map(|&j| (j, false)));
            }
        }
    }
    eprintln!("translated ({:.1} s)", t0.elapsed().as_secs_f64());
    crate::rec::report();
    if !table::on() {
        let mut todo: Vec<ItemId> = order.iter().copied().filter(|&i| { let c = level::item_mask(i).0; !incidental(c) && (!support(c) || decl(c).proj.is_some()) }).chain(roots.iter().copied()).collect();
        let mut kept: Set<ItemId> = todo.iter().copied().collect();
        while let Some(i) = todo.pop() { if let Some(t) = texts.get(&i) { todo.extend(t.deps.iter().filter(|&&d| kept.insert(d))) } }
        let n = order.len();
        order.retain(|i| kept.contains(i));
        eprintln!("{} of Lean's auxiliary items are named by nothing", n - order.len());
    }
    let by_module = files(&order, &|i| &texts[&i].deps);
    let _ = std::fs::remove_dir_all(format!("{out}/draft"));
    std::fs::create_dir_all(format!("{out}/draft")).unwrap();
    // A lemma that goes by what it states belongs to the first item that has it, and is named after it.
    let (mut ms, mut again): (Vec<&u32>, Vec<ItemId>) = (by_module.keys().collect(), vec![]);
    ms.sort();
    for &i in ms.into_iter().flat_map(|m| &by_module[m]) {
        let new: Vec<&String> = texts[&i].names.iter().filter(|n| n.contains("-found_")).collect();
        for n in &new { if crate::names::names().found(n.to_string()) == **n { let user = base::item_name(i, "main"); crate::names::names().name_found(n, if user.contains('◌') { "inst" } else { &user }) } }
        if !new.is_empty() { again.push(i) }
    }
    if !again.is_empty() {
        let res: Vec<OnceLock<Text>> = again.iter().map(|_| OnceLock::new()).collect();
        each(threads, &again, true, Some(open), |t, k| { let _ = res[k].set(safe(t, again[k])); });
        for (k, r) in res.into_iter().enumerate() { texts.insert(again[k], r.into_inner().unwrap()); }
        let _ = std::fs::write(format!("{out}/casts.tsv"), crate::names::names().casts());
    }
    for is in by_module.values() {
        let mut found: Set<String> = Set::default();
        for i in is {
            let t = texts.get_mut(i).unwrap();
            let again: Vec<String> = t.names.iter().filter(|n| crate::names::names().is_found(n) && !found.insert(n.to_string())).cloned().collect();
            t.lines.retain(|l| !again.iter().any(|n| l[9..].strip_prefix(n.as_str()).is_some_and(|r| r.starts_with('"'))));
            t.names.retain(|n| !again.contains(n)); t.declared.retain(|n| !again.contains(n));
        }
    }
    if !closed.is_empty() { std::fs::write(format!("{out}/draft/Closed.jsonl"), format!("{{\"module\":\"Closed\",\"lean_file\":\"\",\"order\":0}}\n{}\n", closed.join("\n"))).unwrap() }
    let mods: Vec<u32> = by_module.keys().copied().collect();
    parallel(threads, mods.len(), || (), |_, k| {
        let m = &env().modules[mods[k] as usize];
        let is = &by_module[&mods[k]];
        if is.iter().all(|i| texts[i].lines.is_empty()) { return }
        let name = table::client_module(mods[k], &crate::names::names().module(&m.name));
        let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{out}/draft/{name}.jsonl")).unwrap());
        writeln!(f, "{{\"module\":\"{name}\",\"lean_file\":\"{}.lean\",\"order\":{}}}", m.name.replace('.', "/"), mods[k]).unwrap();
        for i in is { for l in &texts[i].lines { writeln!(f, "{l}").unwrap() } }
    });
    let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{out}/fail.tsv")).unwrap());
    let mut kinds: Map<&str, u32> = Map::default();
    for &i in &order {
        if let Some(x) = &texts[&i].fail {
            *kinds.entry(x.kind).or_default() += 1;
            let fail_name = base::item_name(i, "main");
            writeln!(f, "{}\t{}\t{}\t{fail_name}", level::show_item(i), x.kind, x.msg.replace(['\n', '\t'], " ").chars().take(400).collect::<String>()).unwrap()
        }
    }
    drop(f);
    std::fs::write(format!("{out}/changed.tsv"), crate::decast::changed()).unwrap();
    if table::held() { std::fs::write(format!("{out}/held.tsv"), sigs::table()).unwrap() }
    let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{out}/open.tsv")).unwrap());
    for &i in &order { if open.contains(&i) && !open_by_mark(level::item_mask(i).0) { writeln!(f, "{}", level::show_item(i)).unwrap() } }
    if !table::on() { table::write(&format!("{out}/interface.tsv"), &order.iter().filter(|&&i| !base::is_base(i)).map(|&i| (i, open.contains(&i), texts[&i].declared.clone())).collect::<Vec<_>>()) }
    let bytes: usize = texts.values().flat_map(|t| &t.lines).map(|l| l.len()).sum();
    let mut slow: Vec<(u64, ItemId)> = texts.iter().map(|(&i, t)| (t.micros, i)).collect();
    slow.sort_by(|a, b| b.cmp(a));
    println!("tr: {} items, {} MB, failures by kind {:?} (see fail.tsv), {:.1} s; slowest {}", order.len(), bytes >> 20, kinds, t0.elapsed().as_secs_f64(),
        slow.iter().take(5).map(|s| format!("{} {:.1} s", level::show_item(s.1), s.0 as f64 / 1e6)).collect::<Vec<_>>().join(", "));
}
