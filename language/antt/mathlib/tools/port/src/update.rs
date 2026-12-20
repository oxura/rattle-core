// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! tr marks DUMP: a row for each declaration that has a place in Lean's sources: name, module, kind, marks of its type, of its value, and of both without instances.
//! tr update DUMP MARKS: what differs from the version that MARKS describes. A row has a word, the name, the module, and the old name or module.
//! The words: new, gone, renamed, moved; restated (another type), redefined (another body), respelled (only by what was renamed),
//! repathed (only in instance arguments), under (unchanged, but it names a restated or redefined definition, which ends the row).
use crate::env::*;
use crate::util::*;
use std::hash::Hasher;

fn text(s: &str) -> u64 { let mut h = std::collections::hash_map::DefaultHasher::new(); h.write(s.as_bytes()); h.finish() }
/// Without the module of a private name and the scopes of a hygienic one.
fn plain(c: Name) -> String {
    let s = show(c).split("._@.").next().unwrap();
    match s.strip_prefix("_private.").and_then(|r| r.split_once(".0.")) { Some((_, n)) => format!("_private.{n}"), None => s.into() }
}
fn written(c: Name) -> bool { decl(c).range.is_some() && !incidental(c) && !matches!(decl(c).kind, Kind::Ctor { .. } | Kind::Rec(_)) }
/// A generated definition counts by what it is, since its number moves.
fn stands(c: Name, seen: &mut Map<Name, Option<u64>>) -> Option<u64> {
    if let Some(&r) = seen.get(&c) { return r }
    seen.insert(c, Some(0));
    let d = decl(c);
    let r = match d.kind {
        Kind::Thm(_) => None,
        Kind::Def(v, _) | Kind::Opaque(v) if !written(c) && d.proj.is_none() && !d.aux_rec && !d.no_confusion => Some(env().mark(v, &d.levels, &[], &mut |k| stands(k, seen))),
        _ => Some(text(&plain(c))),
    };
    seen.insert(c, r);
    r
}
struct Row { module: String, kind: String, ty: u64, value: u64, bare: u64 }
fn rows() -> Vec<(Name, Row)> {
    let mut seen = Map::default();
    let mute: Vec<u64> = env().decls.iter().map(|d| d.as_ref().map_or(0, |d| env().binders(d.ty).iter().take(64).enumerate().fold(0, |m, (k, b)| m | ((b.1 == Bi::Inst) as u64) << k))).collect();
    env().modules.iter().flat_map(|m| m.decls.iter().map(move |&c| (m, c))).filter(|x| written(x.1)).map(|(m, c)| {
        let d = decl(c);
        let mut mark = |e: Raw, named: bool| env().mark(e, &d.levels, &[], &mut |k| if named && k == c { Some(7) } else { stands(k, &mut seen) });
        let (kind, value) = match &d.kind {
            Kind::Thm(v) => ("theorem", env().mark(*v, &d.levels, &[], &mut |k| Some(text(&plain(k))))),
            Kind::Def(v, _) | Kind::Opaque(v) => (if d.instance { "instance" } else { "definition" }, mark(*v, true)),
            Kind::Ind(i) => ("type", i.ctors.iter().fold(0u64, |h, &k| h.rotate_left(7) ^ mark(decl(k).ty, true) ^ env().binders(decl(k).ty)[i.params..].iter().fold(0u64, |h, b| h.rotate_left(5) ^ text(show(b.0))) * i.fields.is_some() as u64)),
            _ => ("axiom", 0),
        };
        let ty = env().mark(d.ty, &d.levels, &[], &mut |k| stands(k, &mut seen));
        let mut bare = |e: Raw| env().mark(e, &d.levels, &mute, &mut |k| stands(k, &mut seen));
        let bare = bare(d.ty) ^ match &d.kind { Kind::Def(v, _) | Kind::Opaque(v) => bare(*v).rotate_left(1), Kind::Ind(_) => value, _ => 0 };
        (c, Row { module: m.name.clone(), kind: kind.into(), ty, value, bare })
    }).collect()
}
pub fn marks(_: &[String]) { for (c, r) in rows() { println!("{}\t{}\t{}\t{:x}\t{:x}\t{:x}", plain(c), r.module, r.kind, r.ty, r.value, r.bare) } }
pub fn main(args: &[String]) {
    let file = std::fs::read_to_string(&args[0]).unwrap();
    let mut old: Map<&str, Row> = file.lines().map(|l| { let w: Vec<&str> = l.split('\t').collect();
        (w[0], Row { module: w[1].into(), kind: w[2].into(), ty: u64::from_str_radix(w[3], 16).unwrap(), value: u64::from_str_radix(w[4], 16).unwrap(), bare: u64::from_str_radix(w[5], 16).unwrap() }) }).collect();
    let new = rows();
    let names: Set<String> = new.iter().map(|x| plain(x.0)).collect();
    let key = |r: &Row| (r.kind.clone(), r.ty, if r.kind == "theorem" { 0 } else { r.value });
    let mut lost: Map<_, Vec<&str>> = Map::default();
    for (n, r) in &old { if !names.contains(*n) { lost.entry(key(r)).or_default().push(n) } }
    let (mut moved, mut count): (Set<Name>, Map<&str, usize>) = Default::default();
    let mut out = vec![];
    for (c, r) in &new {
        let n = plain(*c);
        let was = if old.contains_key(&*n) { Some(n.clone()) } else { lost.get_mut(&key(r)).and_then(|v| v.pop()).map(String::from) };
        let Some(o) = was.as_ref().and_then(|w| old.remove(&**w)) else { out.push((*c, "new", String::new())); continue };
        let what = if was.as_ref() != Some(&n) { "renamed" } else if o.kind != r.kind || o.ty != r.ty { "restated" } else if o.value != r.value { if r.kind == "theorem" { "reproved" } else { "redefined" } } else if o.module != r.module { "moved" } else { "same" };
        let what = if matches!(what, "restated" | "redefined") && o.kind == r.kind && o.bare == r.bare { "repathed" } else { what };
        if matches!(what, "restated" | "redefined") && r.kind != "theorem" { moved.insert(*c); }
        out.push((*c, what, if what == "renamed" { was.unwrap() } else if o.module != r.module { o.module } else { String::new() }));
    }
    // A restatement that only follows a renaming has the old mark once the old names are put back.
    let back: Map<Name, u64> = out.iter().filter(|x| x.1 == "renamed").map(|x| (x.0, text(&x.2))).collect();
    let before: Map<&str, (&str, &str)> = file.lines().map(|l| { let w: Vec<&str> = l.split('\t').collect(); (w[0], (w[3], w[4])) }).collect();
    let mut seen: Map<Name, Option<u64>> = back.iter().filter(|x| !matches!(decl(*x.0).kind, Kind::Thm(_))).map(|(&c, &h)| (c, Some(h))).collect();
    for (c, what, more) in &mut out {
        let d = decl(*c);
        let mut mark = |e: Raw| format!("{:x}", env().mark(e, &d.levels, &[], &mut |k| if k == *c { Some(7) } else { stands(k, &mut seen) }));
        let same = match (*what, &d.kind) { ("restated", Kind::Thm(_)) => mark(d.ty) == before[&*plain(*c)].0, ("restated" | "redefined", Kind::Def(v, _)) => (&*mark(d.ty), &*mark(*v)) == before[&*plain(*c)], _ => false };
        if same { *what = "respelled"; moved.remove(c); }
        if matches!(*what, "same" | "moved" | "reproved" | "respelled") {
            let mut us = env().constants(d.ty);
            if let Kind::Def(v, _) | Kind::Opaque(v) = d.kind { us.extend(env().constants(v)) }
            if let Some(&u) = us.iter().find(|u| moved.contains(u)) { if *what != "moved" { (*what, *more) = ("under", plain(u)) } }
        }
    }
    for (c, what, more) in out {
        *count.entry(what).or_default() += 1;
        if !matches!(what, "same" | "reproved") { println!("{what}\t{}\t{}\t{more}", plain(c), env().modules[decl(c).module as usize].name) }
    }
    let mut gone: Vec<_> = old.into_iter().collect();
    gone.sort_by(|a, b| (&a.1.module, a.0).cmp(&(&b.1.module, b.0)));
    count.insert("gone", gone.len());
    for (n, r) in gone { println!("gone\t{n}\t{}\t", r.module) }
    eprintln!("{count:?}");
}
