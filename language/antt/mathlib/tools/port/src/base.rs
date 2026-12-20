// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! base/NAMES.tsv: the constants that are written by hand; and the names of items.
//! Its column forms has N for native statements, and E for codes under El.
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::Mode;
use crate::util::*;
use std::sync::OnceLock;

/// The modules of base whose names translated text may use.
pub fn open_module(m: &str) -> bool {
    m.strip_prefix("ml.Base.").is_some_and(|m| "Codes.Fields Codes.Inductive Data Encode Exact.Aliases Exact.Cases Exact.Explicit Exact.Paths Exact.Short Given Lemmas Mere Nat Nat.Laws Notation.Classes Plain Primitives Quot Rat Reads Real Solve Steps".split(' ').any(|x| x == m))
}
pub struct Row {
    pub pattern: Vec<bool>, pub part: String, pub antt: String, pub module: String,
    /// mode, name, and the name of its code if that follows
    pub binders: Vec<(Mode, String, Option<(Mode, String)>)>,
    pub native: bool, pub open: String,
}
static ROWS: OnceLock<Map<Name, Vec<Row>>> = OnceLock::new();
/// Rows of the part twin: a type that antt's libraries have. The row's module gives its name and its constructors' names, and the rest is generated over it.
/// For a definition the row names the library's function, which is its body, and what unfolds with it.
pub struct Twin { pub module: String, pub labels: Vec<String>, pub line: Vec<String> }
static TWINS: OnceLock<Map<Name, Twin>> = OnceLock::new();
pub fn twin(item: ItemId) -> Option<&'static Twin> { let (c, z) = level::item_mask(item); if z == 0 { TWINS.get()?.get(&c).filter(|_| !matches!(decl(c).kind, Kind::Thm(_)) || level::plain(c).is_empty()) } else { None } }
pub fn twins() -> bool { TWINS.get().is_some_and(|t| !t.is_empty()) }
/// A structure whose twin has no η: its module has mk, the fields by their labels, eta, iota and coded.
pub fn made(item: ItemId) -> Option<&'static Twin> { TWINS.get()?.get(&item).filter(|t| t.line.first().is_some_and(|w| w == "made")) }
/// A pair of a datum and a law that is stored in another form (Stored, store, law), with η. The rest of the line opens the law.
pub fn view(s: ItemId) -> bool { made(s).is_some_and(|t| t.line.get(1).is_some_and(|w| w == "view")) }
/// The labels of its datum and of what it stores, if it is a record.
pub fn view_labels(s: ItemId) -> Option<[&'static str; 2]> { made(s).filter(|t| view(s) && t.labels.len() > 2).map(|t| [&t.labels[0][..], &t.labels[2][..]]) }
pub fn made_name(s: Name, part: &str) -> String { if part.starts_with(char::is_uppercase) { format!("{}-{part}", show(s)) } else { format!("{}_{part}", show(s).to_lowercase()) } }
/// It needs no use line.
pub fn whole_path(name: &str) -> bool { name.starts_with("std.") || name.starts_with("native.") || name.starts_with("Prim.") || name.starts_with("ml.") }
const TYPES: &str = "ml.Base.Std.Types";
/// For each twin of a type: its module, and the names there of the type and its constructors with the names that the translation gives them.
fn aliases() -> Vec<(&'static str, Vec<(String, String)>)> {
    let mut r: Vec<_> = TWINS.get().into_iter().flatten().filter(|t| t.1.module != "-").map(|(&c, t)| {
        let Kind::Ind(i) = &decl(c).kind else { panic!("{} is no type", show(c)) };
        let own = if t.module.starts_with("ml.") { vec![show(c).to_string()] } else { t.line.clone() };
        (&t.module[..], own.into_iter().zip([item_name(c, "main")].into_iter().chain(i.ctors.iter().map(|&k| item_name(k, "con")))).collect())
    }).collect();
    r.sort();
    r
}
/// The module of a twin's name, of its constructor's, or of a part.
pub fn twin_home(name: &str) -> Option<&'static str> {
    static HOMES: OnceLock<Map<String, &'static str>> = OnceLock::new();
    if whole_path(name) { return Some("Prim") }
    HOMES.get_or_init(|| {
        let parts = TWINS.get().into_iter().flatten().filter(|t| made(*t.0).is_some()).flat_map(|(&c, t)| "mk eta iota coded rec beta store Stored".split(' ').chain(t.labels.iter().map(|l| &l[..])).map(move |p| (made_name(c, p), &t.module[..])));
        parts.chain(aliases().into_iter().flat_map(|(m, xs)| xs.into_iter().map(move |x| { let own = m.starts_with("ml.") && x.0 == x.1; (x.1, if own { m } else { TYPES }) }))).collect()
    }).get(name).copied()
}
fn binder(s: &str) -> (Mode, String) {
    let mut c = s.chars();
    let m = match c.next() { Some('{') => Mode::Implicit, Some('⦃') => Mode::Inst, _ => Mode::Explicit };
    c.next_back();
    (m, c.as_str().into())
}
pub fn load(path: &str) {
    let (mut m, mut twins): (Map<Name, Vec<Row>>, Map<Name, Twin>) = Default::default();
    for l in std::fs::read_to_string(path).unwrap().lines().skip(1) {
        let w: Vec<&str> = l.split('\t').collect();
        if w.len() < 5 { continue }
        let Some(c) = find(w[0]) else { continue };
        if w[2] == "twin" { twins.insert(c, Twin { module: w[4].into(), labels: w[3][1..].split(',').filter(|l| !l.is_empty()).map(String::from).collect(), line: w.get(5).map_or("", |x| x).split_whitespace().map(String::from).collect() }); continue }
        let n = decl(c).levels.len();
        let pattern = if w[1] == "generic" { vec![false; n] } else { w[1].chars().map(|x| x == '0').collect() };
        let get = |i: usize| w.get(i).copied().unwrap_or("");
        let binders = get(5).split_whitespace().map(|b| { let (x, c) = b.split_once('+').map_or((b, None), |(x, c)| (x, Some(binder(c)))); let x = binder(x); (x.0, x.1, c) }).collect();
        m.entry(c).or_default().push(Row { pattern, part: w[2].into(), antt: w[3].into(), module: w[4].into(), binders, native: get(6) == "N", open: if get(7) == "abbrev" && w[2] == "main" && sealed(c) && (w[3].ends_with(['◌', 'ᵖ']) || shut(c)) { "unfoldable" } else { get(7) }.into() });
    }
    let _ = ROWS.set(m);
    let _ = TWINS.set(twins);
}
pub fn all(c: Name) -> &'static [Row] { ROWS.get().and_then(|m| m.get(&c)).map_or(&[], |v| &v[..]) }
pub fn rows(c: Name) -> Vec<&'static Row> { all(c).iter().filter(|r| r.part == "main").collect() }
pub fn row(item: ItemId, part: &str) -> Option<&'static Row> {
    let (c, p) = level::item_const(item);
    let part = if part == "code" { "main" } else { part };
    all(c).iter().find(|r| r.part == part && r.pattern == p)
}
pub fn is_base(item: ItemId) -> bool { row(item, "main").is_some() }
/// Its Lean value is not translated: the base has it, or it is a theorem with a twin.
pub fn valueless(item: ItemId) -> bool { is_base(item) || twin(item).is_some() && matches!(decl(level::item_mask(item).0).kind, Kind::Thm(_)) }
pub fn pattern_text(p: &[bool]) -> String { if p.contains(&true) { p.iter().map(|&z| if z { '0' } else { '_' }).collect() } else { String::new() } }
pub fn item_name(item: ItemId, part: &str) -> String {
    if let Some(r) = row(item, part) { return r.antt.clone() }
    if let Some(n) = crate::note::name(item, part) { return n }
    let (c, p) = level::item_const(item);
    // the library may have a lemma of that name with another statement
    if part.starts_with("aux") && crate::table::has(item) { return crate::names::names().item(c, &pattern_text(&p), &format!("client_{part}")) }
    let n = crate::names::names().item(c, &pattern_text(&p), crate::rec::part(item, part));
    if level::is_copy(item) { crate::sig::copied(&n, item) }
    n
}
pub fn field_label(item: ItemId, i: usize) -> String {
    if let Some(r) = row(item, "fields") { return r.antt.split(',').nth(i).unwrap().into() }
    if let Some(l) = twin(item).and_then(|t| t.labels.get(i)) { return l.clone() }
    crate::ind::label(item, i)
}
/// The labels of a generated structure.
pub fn labels(item: ItemId) -> Vec<String> { twin(item).map_or_else(|| crate::names::fields(level::item_mask(item).0), |t| t.labels[..t.labels.len() - view_labels(item).is_some() as usize].to_vec()) }
