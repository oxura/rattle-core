// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads base/NAMES.tsv, the table of Lean constants for which the base library has a declaration written by hand.
//! Gives the AnTT name of each part of an item: the table's if it has a row, else the one that names.rs makes.
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::Mode;
use crate::util::*;
use std::sync::OnceLock;

/// The modules of base whose names translated text may use.
pub fn open_module(m: &str) -> bool { m.strip_prefix("ml.Base.").is_some_and(|m| ["Explicit", "Primitives", "Lemmas", "Data", "Classes", "Nat", "NatLaws", "Quot", "Inductive", "Paths", "Short", "Cases"].contains(&m.split('.').next().unwrap())) }
pub struct Row {
    /// For each level parameter: whether it is zero.
    pub pattern: Vec<bool>,
    pub part: String, pub antt: String, pub module: String,
    /// The mode and name of each binder, and those of its code if that follows.
    pub binders: Vec<(Mode, String, Option<(Mode, String)>)>,
    /// Its proofs have native shapes; else all are El.
    pub native: bool,
    /// How it unfolds: abbrev, unfoldable, shut, con or data.
    pub open: String,
}
static ROWS: OnceLock<Map<Name, Vec<Row>>> = OnceLock::new();
fn binder(s: &str) -> (Mode, String) {
    let mut c = s.chars();
    let m = match c.next() { Some('{') => Mode::Implicit, Some('⦃') => Mode::Inst, _ => Mode::Explicit };
    c.next_back();
    (m, c.as_str().into())
}
pub fn load(path: &str) {
    let mut m: Map<Name, Vec<Row>> = Map::default();
    for l in std::fs::read_to_string(path).unwrap().lines().skip(1) {
        let w: Vec<&str> = l.split('\t').collect();
        if w.len() < 5 { continue }
        let Some(c) = find(w[0]) else { continue };
        let n = decl(c).levels.len();
        let pattern = if w[1] == "generic" { vec![false; n] } else { w[1].chars().map(|x| x == '0').collect() };
        let get = |i: usize| w.get(i).copied().unwrap_or("");
        let binders = get(5).split_whitespace().map(|b| { let (x, c) = b.split_once('+').map_or((b, None), |(x, c)| (x, Some(binder(c)))); let x = binder(x); (x.0, x.1, c) }).collect();
        m.entry(c).or_default().push(Row { pattern, part: w[2].into(), antt: w[3].into(), module: w[4].into(), binders, native: get(6) == "N", open: get(7).into() });
    }
    let _ = ROWS.set(m);
}
pub fn all(c: Name) -> &'static [Row] { ROWS.get().and_then(|m| m.get(&c)).map_or(&[], |v| &v[..]) }
pub fn rows(c: Name) -> Vec<&'static Row> { all(c).iter().filter(|r| r.part == "main").collect() }
pub fn row(item: ItemId, part: &str) -> Option<&'static Row> {
    let (c, p) = level::item_const(item);
    let part = if part == "code" { "main" } else { part };
    all(c).iter().find(|r| r.part == part && r.pattern == p)
}
pub fn is_base(item: ItemId) -> bool { row(item, "main").is_some() }
pub fn pattern_text(p: &[bool]) -> String { if p.contains(&true) { p.iter().map(|&z| if z { '0' } else { '_' }).collect() } else { String::new() } }
pub fn item_name(item: ItemId, part: &str) -> String {
    if let Some(r) = row(item, part) { return r.antt.clone() }
    let (c, p) = level::item_const(item);
    crate::names::names().item(c, &pattern_text(&p), part)
}
pub fn field_label(item: ItemId, i: usize) -> String {
    if let Some(r) = row(item, "fields") { return r.antt.split(',').nth(i).unwrap().into() }
    crate::ind::label(item, i)
}
