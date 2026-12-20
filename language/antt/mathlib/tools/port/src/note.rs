// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Notation: terms of out.rs are written by the rows of base/notation/TrNote.lean. A row is a Lean abbrev, whose translated body is the pattern.
use crate::big::Big;
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, E, LN};
use crate::tr::*;
use crate::util::*;
use std::sync::{Arc, LazyLock, OnceLock, RwLock};

type Fix = Option<(char, u16)>;
#[derive(Default)]
pub struct Row { lean: String, rule: bool, main: String, form: String, fix: [Fix; 2], home: [String; 2], also: bool, /** 1 to 4: the flags checked, cat, after and shown */ checked: u8, num: Option<String>, lit: Option<String>, head: Vec<String>, late: Option<String>, var: Option<String>, levels: bool, wrap: Vec<String>, pattern: bool, soft: bool, el: bool, pub never: bool, first: bool, novar: Option<String> }
static ROWS: OnceLock<Vec<Row>> = OnceLock::new();
static BY: OnceLock<Map<Name, usize>> = OnceLock::new();
static FIX: OnceLock<Map<String, (char, u16)>> = OnceLock::new();
fn rows() -> &'static [Row] { ROWS.get().map_or(&[], |r| &r[..]) }
pub fn row(c: Name) -> Option<&'static Row> { BY.get()?.get(&c).map(|&k| &rows()[k]) }
/// Reads the rows, and joins their constants to the dump where it has all that they name.
pub fn join(env: &mut Env, base: &str) {
    let (mut rs, mut fix) = (vec![], Map::default());
    let own = std::fs::read_to_string(format!("{base}/../src/Base/Notation.antt")).unwrap_or_default();
    let table = std::fs::read_to_string(format!("{base}/../NAMES.tsv")).unwrap_or_default();
    let text = std::fs::read_to_string(format!("{base}/TrNote.lean")).unwrap();
    for l in text.lines().skip_while(|l| !l.starts_with("end TrMeta")) {
        let rule = l.starts_with("rule ");
        if !rule && !l.starts_with("note ") { continue }
        let q: Vec<&str> = l.splitn(3, '"').collect();
        let w: Vec<&str> = q[1].split(' ').collect();
        let twin = |c: &str| table.lines().any(|l| l.strip_prefix(c).is_some_and(|l| l.starts_with("\tgeneric\ttwin")));
        if w.iter().any(|x| x.strip_prefix("twin=").is_some_and(|c| !twin(c)) || x.strip_prefix("alone=").is_some_and(twin)) { continue }
        let mut r = Row { lean: format!("{}.{}", if rule { "TrRw" } else { "TrNote" }, q[0][5..].trim()), rule, ..Default::default() };
        if !rule {
            let f = |s: &str| if s == "-" { None } else { Some((s.chars().next().unwrap(), s[1..].parse::<u16>().unwrap())) };
            let (a, b) = w[2].split_once('/').unwrap_or((w[2], w[2]));
            (r.main, r.form, r.fix) = (w[0].into(), if w[1] == "-" { "" } else { w[1] }.into(), [f(a), f(b)]);
            for (n, x) in [(&r.main, r.fix[0]), (&r.form, r.fix[1])] { if let Some(x) = x { fix.insert(n.clone(), x); } }
        }
        for x in &w[if rule { 0 } else { 3 }..] {
            if let Some(h) = x.strip_prefix('@') { let (a, b) = h.split_once('/').unwrap_or((h, h)); r.home = [a.into(), b.into()] }
            else if let Some(v) = x.strip_prefix("num=") { r.num = Some(v.into()) }
            else if let Some(v) = x.strip_prefix("lit=") { r.lit = Some(v.into()) }
            else if let Some(v) = x.strip_prefix("head=") { r.head = v.split(',').map(String::from).collect() }
            else if let Some(v) = x.strip_prefix("late=") { r.late = Some(v.into()) }
            else if let Some(v) = x.strip_prefix("var=") { r.var = Some(v.into()) }
            else if let Some(v) = x.strip_prefix("wrap=") { r.wrap = v.split(',').map(String::from).collect() }
            else if *x == "levels" { r.levels = true }
            else if *x == "pattern" { r.pattern = true }
            else if *x == "soft" { r.soft = true }
            else if *x == "el" { r.el = true }
            else if *x == "never" { r.never = true }
            else if *x == "first" { r.first = true }
            else if let Some(v) = x.strip_prefix("novar=") { r.novar = Some(v.into()) }
            else if *x == "also" { r.also = true } else if *x == "checked" { r.checked = 1 } else if *x == "cat" { r.checked = 2 } else if *x == "after" { r.checked = 3 } else if *x == "shown" { r.checked = 4 }
        }
        rs.push(r);
    }
    let want: Vec<(&str, bool)> = rs.iter().map(|r| (&r.lean[..], !r.rule && !r.also && r.home[0].is_empty())).collect();
    env.join_notes(&format!("{base}/TrNote.dump"), &want);
    for (n, x) in [("◌≐◌", ('n', 4)), ("◌≭◌", ('n', 4)), ("◌⟺◌", ('n', 0)), ("◌≡◌", ('n', 4)), ("◌≢◌", ('n', 4)), ("¬◌", ('n', 3)), ("◌∨₁◌", ('r', 1)), ("◌⊎◌", ('r', 1)), ("◌↔◌", ('n', 0)), ("◌∙◌", ('r', 30))] { fix.insert(n.into(), x); }
    for o in ["≤", "<", "≥", ">", "∣", "⊆ₗ", "⊂ₗ"] { fix.insert(format!("◌{o}◌"), ('n', 50)); fix.insert(format!("◌{o}ᵖ◌"), ('n', 50)); }
    for l in own.lines() { if let Some((k, rest)) = l.split_once(' ').filter(|x| x.0.starts_with("infix")) { let mut w = rest.split(' '); let p = w.next().unwrap().parse().unwrap(); for x in w { fix.insert(x.into(), (k.chars().nth(5).unwrap_or('n'), p)); } } }
    let _ = BY.set(rs.iter().enumerate().filter_map(|(k, r)| Some((env.ids.get(&r.lean).copied().filter(|&c| env.decls[c as usize].is_some())?, k))).collect());
    let _ = FIX.set(fix);
    let _ = ROWS.set(rs);
}
pub fn fixity(s: &str) -> Fix { FIX.get()?.get(s).copied() }
/// The line that stands before the declaration of s.
pub fn fixity_line(s: &str) -> Option<String> { let (a, p) = fixity(s)?; Some(format!("{} {p} {s}\n", match a { 'l' => "infixl", 'r' => "infixr", _ => "infix" })) }
/// For names.rs: each name of the table, its constant, whether it is the constant's own, and its module if the base has it.
pub fn names() -> Vec<(&'static str, Option<Name>, bool, &'static str)> {
    let mut v = vec![("◌≐◌", None, false, "ml.Base.Logic"), ("◌≭◌", None, false, "ml.Base.Logic"), ("◌⟺◌", None, false, "ml.Base.Logic"), ("ℕ#", None, false, "ml.Base.Notation"), ("⟨◌⟩", None, false, "ml.Base.Codes"), ("⟦◌⟧", None, false, "ml.Base.Notation"), ("CoeFun", None, false, "ml.Base.Notation"), ("↥◌", None, false, "ml.Base.Notation"), ("CoeSort", None, false, "ml.Base.Notation"),
        ("∃", None, false, "ml.Base.Logic"), ("↥₁◌", None, false, "ml.Base.Notation"), ("CoeType", None, false, "ml.Base.Notation"), ("⇓", None, false, "ml.Base.Notation"), ("⇑", None, false, "ml.Base.Notation"), ("Unwrap", None, false, "ml.Base.Notation"), ("Wrap", None, false, "ml.Base.Notation")];
    for x in "∀₂ᵖ ∀₃ᵖ ∀₄ᵖ ∀₅ᵖ ∀₆ᵖ ∃₂ᵖ ∃₃ᵖ ∃₄ᵖ ∃₂ ∃₃ ∃₄".split(' ') { v.push((x, None, false, "ml.Base.Logic")) }
    if rows().is_empty() { return vec![] }
    for r in rows() { if r.rule { continue } let c = find(&r.lean).filter(|_| !r.also); v.push((&r.main, c, true, &r.home[0])); if !r.form.is_empty() { v.push((&r.form, c, false, &r.home[1])) } }
    v
}
pub fn name(item: ItemId, part: &str) -> Option<String> {
    let r = row(item)?;
    match part { "main" | "code" => Some(r.main.clone()), "form" => Some(r.form.clone()), _ => None }
}
pub fn is_pattern(name: &str) -> bool { crate::names::names().constant(name).and_then(row).is_some_and(|r| r.pattern) }
/// antt's own name for a constructor.
pub fn own(con: &str) -> Option<&'static str> { row(*RULES.get()?.cons.get(con)?).filter(|r| !r.home[0].is_empty()).map(|r| &r.main[..]) }
/// The notation for a constructor, where the item that is being written may use it.
pub fn pattern(tr: &mut Tr, con: &str) -> Option<&'static str> {
    let rs = RULES.get()?;
    let &c = rs.cons.get(con)?;
    if let Some(x) = own(con) { return Some(x) }
    if rs.pos[c as usize] >= rs.pos[level::item_mask(tr.l.item).0 as usize] { return None }
    tr.l.used.insert((c, "main"));
    Some(&row(c)?.main)
}
/// The slots of a row's constant.
pub fn slots(tr: &mut Tr, item: ItemId, row: &Row) -> Vec<Slot> {
    let (c, ls) = tr.own(item);
    let sig = tr.sig(item);
    let t = tr.cx.const_type(c, ls);
    let (xs, r) = tr.open_sig(t, &sig);
    let mut binders = tr.binders(&xs, &sig, &sig.takes, false);
    if let Some(k) = row.late.as_ref().and_then(|n| binders.iter().position(|b| b.name == *n)) {
        binders[k].mode = Mode::Implicit;
        let (x, at) = (tr.l.o.var(binders[k].var), binders.iter().position(|b| b.mode == Mode::Explicit).unwrap() + 1);
        let (ty, var) = (tr.l.o.raw("i$, [ 1 = 1 ↦ $ ]", &[binders[k].ty, x]), tr.l.o.new_var("by", 999));
        binders.insert(at, Binder { mode: Mode::Explicit, name: "by".into(), var, ty });
    }
    if row.home[0].is_empty() && !row.rule {
        let told = told(&tr.l.o, binders.iter().filter(|b| b.mode == Mode::Explicit).map(|b| b.ty).collect());
        for b in &mut binders { if b.mode == Mode::Inst && told.contains(&b.var) { b.mode = Mode::Implicit } }
    }
    let slot = |name: &str, result, body| Slot { name: name.into(), lean: show(c).into(), kind: "def", levels: level::level_params(item), binders: binders.clone(), result, body: Body::Term(body), abbrev: true, instance: false, unfolding: vec![], mutual: 0 };
    if row.rule {
        let ys = tr.cx.spine(r).1;
        let (a, b) = if let Sort(_) = tr.cx.n(ys[0]) { (tr.ty(ys[1]), tr.ty(ys[2])) } else { (tr.val(ys[1]), tr.val(ys[2])) };
        return vec![slot("", a, b)];
    }
    let v = tr.cx.const_value(c, ls).unwrap();
    let b = tr.cx.beta(v, &xs);
    // the row's own type knows nothing of seal.rs
    let t = tr.cx.infer(b);
    let (mut todo, mut seen, mut r) = (vec![t], Set::default(), r);
    while let Some(e) = todo.pop() { if seen.insert(e) { if matches!(tr.cx.n(e), Const(k, _) if env().casts.contains(&k)) { r = t } tr.cx.n(e).map(|x, _| { todo.push(x); x }); } }
    let result = tr.result(r, sig.res);
    let body = if sig.res == Res::Former { tr.ty(b) } else { tr.data_arg(b, r) };
    let body = if row.pattern && RULES.get().is_some() {
        let k = tr.name(tr.cx.head_const(b).unwrap(), "con");
        let vs: Vec<A> = binders.iter().filter(|x| x.mode == Mode::Explicit).map(|x| tr.l.o.var(x.var)).collect();
        tr.l.o.call(&k, "", &vs)
    } else { body };
    let mut out = vec![slot(&row.main, result, body)];
    if sig.res == Res::Pred && !row.form.is_empty() {
        let s = tr.shape_of(b, Style::Native, false);
        let (l, f) = (tr.form_lev(s, b), tr.form_ty(s, b));
        let u = tr.l.o.univ(&l);
        out.push(slot(&row.form, u, f))
    }
    out
}

enum Pat { Var(usize), Bound(V), Global(String, Vec<String>), App(Box<Pat>, Box<Pat>), Named(Box<Pat>, Mode, String, Box<Pat>), Lam(V, String, Box<Pat>), Pi(V, String, Box<Pat>, Box<Pat>), Sigma(V, String, Box<Pat>, Box<Pat>),
    Proj(Box<Pat>, String), Univ(String), Nat(Big) }
impl Pat {
    fn count(&self, i: usize) -> usize {
        match self { Pat::Var(j) => (*j == i) as usize, Pat::App(a, b) | Pat::Named(a, _, _, b) | Pat::Pi(_, _, a, b) | Pat::Sigma(_, _, a, b) => a.count(i) + b.count(i), Pat::Lam(_, _, a) | Pat::Proj(a, _) => a.count(i), _ => 0 }
    }
    fn has(&self, v: V) -> bool {
        match self { Pat::Bound(w) => *w == v, Pat::App(a, b) | Pat::Named(a, _, _, b) | Pat::Pi(_, _, a, b) | Pat::Sigma(_, _, a, b) => a.has(v) || b.has(v), Pat::Lam(_, _, a) | Pat::Proj(a, _) => a.has(v), _ => false }
    }
    fn spine(&self) -> (&Pat, Vec<(Mode, &str, &Pat)>) {
        let (mut h, mut xs) = (self, vec![]);
        loop { match h { Pat::App(f, x) => { xs.push((Mode::Explicit, "", &**x)); h = f } Pat::Named(f, m, l, x) => { xs.push((*m, &l[..], &**x)); h = f } _ => break } }
        xs.reverse();
        (h, xs)
    }
}
fn pat(o: &Out, vars: &[V], a: A) -> Pat {
    let go = |a| Box::new(pat(o, vars, a));
    let hint = |v: V| o.text(o.vars[v as usize].hint).to_string();
    match o.n(a) {
        AN::Var(v) => vars.iter().position(|&w| w == v).map_or(Pat::Bound(v), Pat::Var),
        AN::Global(g, l) => Pat::Global(o.text(g).into(), o.text(l).split(", ").filter(|x| !x.is_empty()).map(String::from).collect()),
        AN::App(f, x) => Pat::App(go(f), go(x)),
        AN::Named(f, m, l, x) => Pat::Named(go(f), m, o.text(l).into(), go(x)),
        AN::Lam(v, b) => match *go(b) { Pat::App(f, x) if matches!(*x, Pat::Bound(w) if w == v) && !f.has(v) => *f, b => Pat::Lam(v, hint(v), Box::new(b)) },
        AN::Pi(_, v, t, b) => Pat::Pi(v, hint(v), go(t), go(b)),
        AN::Sigma(v, t, b) => Pat::Sigma(v, hint(v), go(t), go(b)),
        AN::Proj(x, l) => Pat::Proj(go(x), o.text(l).into()),
        AN::Univ(l) => Pat::Univ(o.text(l).into()),
        AN::Nat(k) => Pat::Nat(o.nats[k as usize].clone()),
        AN::Ann(_, e) => pat(o, vars, e),
        n => crate::fail!("note", "no pattern of {n:?}"),
    }
}
struct Rule { lhs: Pat, rhs: Pat, vars: Vec<String>, levels: Vec<String>, need: usize, num: Option<usize>, lit: Option<usize>, checked: u8, head: Option<(usize, Vec<String>)>,
    /** the constant with the slot, and its place */ item: Option<ItemId>, pos: u32, lenient: bool, var: Option<usize>, novar: Option<usize>, strict: bool, soft: bool, /** the structure of each variable */ kinds: Vec<Option<Name>>, /** an instance that must stand as it is */ must: String, /** the type at which the instance is looked up, and the cast */ at: String, cast: Option<bool>, /** a variable and its type */ wrap: Vec<(usize, Pat)> }
#[derive(Default)]
struct Rules { by: Map<String, Vec<Rule>>, /** for λs, by the head of the body */ lams: Map<String, Vec<Rule>>, /** for the λs beside an instance of ConcreteCategory */ family: Map<String, Vec<Rule>>, pos: Vec<u32>, ops: Set<String>, funlike: [String; 6], cons: Map<String, Name>, /** PProd is × */ pairs: bool, /** Lean's names for Prim's */ unit: [String; 2] }
static RULES: OnceLock<Rules> = OnceLock::new();
fn key(p: &Pat) -> Option<String> { match p.spine().0 { Pat::Global(g, _) => Some(g.clone()), Pat::Proj(_, l) => Some(format!(".{l}")), Pat::Lam(_, _, b) => Some(format!(".λ{}", key(b)?.trim_start_matches(".λ"))), _ => None } }
/// Makes the rules, and registers the slots.
pub fn init(open: &'static Set<ItemId>) {
    if RULES.get().is_some() { return }
    let mut rs = Rules { pos: vec![u32::MAX; env().names.len()], ..Default::default() };
    for (k, c) in crate::items::all_constants().into_iter().enumerate() { rs.pos[c as usize] = k as u32 }
    // the signatures that the rows need, on all threads
    let cs: Vec<Name> = rows().iter().filter_map(|r| find(&r.lean)).collect();
    parallel(crate::items::threads(), cs.len(), || { let mut t = Tr::new(); t.open = Some(open); t }, |t, k| { let _ = attempt(|| t.translate(cs[k], false)); });
    let mut tr = Tr::new();
    tr.open = Some(open);
    let own: Map<&str, Name> = names().into_iter().filter_map(|x| Some((x.0, x.1.filter(|_| x.3.is_empty())?))).collect();
    for row in rows() {
        let Some(c) = find(&row.lean).filter(|_| !row.never && (!row.pattern || row.home[0].is_empty())) else { continue };
        let r = attempt(|| {
            let d = tr.translate(c, false);
            if let Some(f) = d.fail { std::panic::panic_any(f) }
            let mut out = vec![];
            for s in &d.slots {
                let s = crate::inst::slot(&mut tr, s);
                if !row.rule && !row.also && row.home[0].is_empty() { crate::pretty::register(&tr.l.o, &s) }
                let Body::Term(b) = s.body else { unreachable!() };
                let (l, r) = if row.rule { (s.result, b) } else { 
                    let (f, mut bs) = (tr.l.o.global(&s.name, &if row.late.is_some() { String::new() } else { s.levels.join(", ") }), s.binders.clone());
                    if let Some(k) = row.late.as_ref().and_then(|n| bs.iter().position(|b| b.name == *n)) {
                        let x = bs.remove(k);
                        bs.iter_mut().find(|b| b.name == "by").unwrap().var = x.var;
                        let told = told(&tr.l.o, vec![x.ty]);
                        bs.retain(|b| b.mode != Mode::Implicit || !told.contains(&b.var));
                    }
                    (b, tr.at_vars(f, &bs))
                };
                let vars: Vec<V> = s.binders.iter().map(|b| b.var).collect();
                let (mut lhs, mut rhs) = (pat(&tr.l.o, &vars, l), pat(&tr.l.o, &vars, r));
                let at = |n: &str| s.binders.iter().position(|b| b.name.trim_end_matches('\'') == n);
                let (num, lit) = (row.num.as_ref().and_then(|n| at(n)), row.lit.as_ref().and_then(|n| at(n)));
                loop {
                    let (Pat::App(f, x), Pat::App(g, y)) = (&lhs, &rhs) else { break };
                    let (&Pat::Var(i), &Pat::Var(j)) = (&**x, &**y) else { break };
                    if i != j || f.count(i) + g.count(i) > 0 || num == Some(i) || lit == Some(i) || row.wrap.iter().chain(&row.var).any(|n| at(n) == Some(i)) { break }
                    let (Pat::App(f, _), Pat::App(g, _)) = (lhs, rhs) else { unreachable!() };
                    (lhs, rhs) = (*f, *g);
                }
                let left = rhs.spine().1.iter().filter(|x| x.0 == Mode::Explicit).count();
                let holes = s.name.matches('◌').count();
                let need = if row.home[0].is_empty() && (holes > 2 || left > 0 || row.fix[0].is_none()) { holes.saturating_sub(left) } else { 0 };
                let mut heads = vec![];
                fn globals<'a>(p: &'a Pat, r: &mut Vec<&'a str>) { let (h, xs) = p.spine(); if let Pat::Global(g, _) = h { r.push(g) } for x in xs { globals(x.2, r) } }
                globals(&rhs, &mut heads);
                let item = heads.iter().filter_map(|g| own.get(g).copied()).max_by_key(|&c| rs.pos[c as usize]);
                let lenient = !row.soft && lhs.spine().1.iter().any(|x| x.0 == Mode::Explicit && !matches!(x.2, Pat::Var(_) | Pat::Nat(_)));
                let kinds = vars.iter().map(|&v| { let x = tr.l.vars.iter().find(|(k, w)| **w == v && !k.1)?.0.0; let t = tr.cx.local_type(x); structure(&mut tr, t) }).collect();
                let head = row.head.first().map(|v| (at(v).unwrap(), row.head[1..].iter().filter_map(|n| find(n)).map(|c| crate::base::item_name(c, "main")).collect()));
                out.push(Rule { lhs, rhs, vars: s.binders.iter().map(|b| b.name.clone()).collect(), levels: s.levels.clone(), need, num, lit, checked: row.checked, head, item, pos: item.map_or(0, |c| rs.pos[c as usize]), lenient, var: row.var.as_ref().and_then(|n| at(n)), novar: row.novar.as_ref().and_then(|n| at(n)), strict: row.levels, soft: row.soft, kinds, must: String::new(), at: String::new(), cast: None,
                    wrap: row.wrap.iter().map(|n| { let k = at(n).unwrap(); (k, pat(&tr.l.o, &vars, s.binders[k].ty)) }).collect() });
            }
            out
        });
        match r {
            Ok(v) => for r in v { match key(&r.lhs) { Some(k) => match k.strip_prefix(".λ") { Some(k) => rs.lams.entry(k.into()).or_default().push(r), None => { let v = rs.by.entry(k).or_default(); v.insert(if row.first { 0 } else { v.len() }, r) } }, None => {} } },
            Err(f) => eprintln!("note {}: {} {}", row.lean, f.kind, f.msg),
        }
    }
    let concrete = find("CategoryTheory.ConcreteCategory");
    for c in crate::items::all_constants() {
        if cast(c).is_none() && !carrier(c) && !(decl(c).instance && concrete.is_some_and(|k| env().constants(decl(c).ty).contains(&k))) { continue }
        STASH.take(); FAMILY.take();
        let Ok(Some(r)) = attempt(|| {
            let d = tr.translate(c, false);
            for s in &d.slots { if s.lean.is_empty() { crate::pretty::register(&tr.l.o, s) } }
            for (lhs, rhs, vars) in FAMILY.take() {
                let (name, vs) = (crate::base::item_name(c, "main"), vars.iter().map(|v| v.0).collect::<Vec<V>>());
                let (g, bs) = (tr.own_global(c, "main"), d.slots.iter().find(|s| s.name == name)?.binders.clone());
                let (me, lhs) = (tr.at_vars(g, &bs), crate::inst::calls(&mut tr, lhs));
                let both = tr.l.o.call("", "", &[me, lhs]);
                rs.family.entry(name.clone()).or_default().push(Rule { lhs: pat(&tr.l.o, &vs, both), rhs: pat(&tr.l.o, &vs, rhs), vars: vars.into_iter().map(|v| v.1).collect(), levels: level::level_params(c), need: 0, num: None, lit: None, checked: 0, head: None,
                    item: Some(c), pos: rs.pos[c as usize], lenient: false, var: None, novar: None, strict: false, soft: false, kinds: vec![], must: name, at: String::new(), cast: None, wrap: vec![] });
            }
            let mut out = vec![];
            for (lhs, rhs, vars) in STASH.take() {
                let (lhs, rhs, vs) = (crate::inst::calls(&mut tr, lhs), crate::inst::calls(&mut tr, rhs), vars.iter().map(|v| v.0).collect::<Vec<V>>());
                let (lhs, rhs) = (pat(&tr.l.o, &vs, lhs), pat(&tr.l.o, &vs, rhs));
                let class = matches!(rhs.spine().0, Pat::Global(g, _) if matches!(&g[..], "⇓" | "⇑" | "↥₁◌" | "⟦◌⟧"));
                let lenient = matches!(rhs, Pat::App(..)) || !class;
                let at = rhs.spine().1.first().filter(|_| class).and_then(|x| key(x.2)).unwrap_or_default();
                out.push(Rule { lhs, rhs, vars: vars.into_iter().map(|v| v.1).collect(), levels: level::level_params(c), need: !lenient as usize, num: None, lit: None, checked: 0, head: None,
                    item: Some(c), pos: rs.pos[c as usize], lenient, var: None, novar: None, strict: false, soft: false, kinds: vec![], must: crate::base::item_name(c, "main"), at, cast: cast(c).map(|x| x.1), wrap: vec![] });
            }
            Some(out)
        }).inspect_err(|f| eprintln!("note {}: {} {}", show(c), f.kind, f.msg)) else { continue };
        for r in r { if let Some(k) = key(&r.lhs) { let v = rs.by.entry(k).or_default(); v.insert(if carrier(c) { v.len() } else { 0 }, r) } }
    }
    for c in crate::items::all_constants() {
        let Kind::Def(v, _) = decl(c).kind else { continue };
        if !env().binders(decl(c).ty).is_empty() || env().size(v) > 12 || !env().constants(v).iter().any(|&k| show(k) == "CategoryTheory.Bundled") { continue }
        let Ok(Some(r)) = attempt(|| {
            let d = tr.translate(c, false);
            let s = d.slots.iter().find(|s| s.name.ends_with("-coded"))?;
            let (Body::Term(b), g) = (&s.body, tr.l.o.global(&s.name, &s.levels.join(", "))) else { return None };
            Some(Rule { lhs: pat(&tr.l.o, &[], *b), rhs: pat(&tr.l.o, &[], g), vars: vec![], levels: s.levels.clone(), need: 0, num: None, lit: None, checked: 0, head: None,
                item: Some(c), pos: rs.pos[c as usize], lenient: false, var: None, novar: None, strict: false, soft: false, kinds: vec![], must: String::new(), at: "-".into(), cast: None, wrap: vec![] })
        }) else { continue };
        if let Some(k) = key(&r.lhs) { rs.by.entry(k).or_default().push(r) }
    }
    let name = |s: &str| find(s).map_or(String::new(), |c| crate::base::item_name(c, "main"));
    for s in ["HAdd.hAdd", "HMul.hMul", "HSub.hSub", "HDiv.hDiv", "Neg.neg", "Inv.inv", "OfNat.ofNat", "OfScientific.ofScientific"] { rs.ops.insert(name(s)); }
    rs.funlike = [name("DFunLike.coe"), name("SetLike.coe"), name("EquivLike.toFunLike"), name("Prod.mk"), name("Set.Elem"), name("Subtype")];
    for r in rows() { if let (true, Some(c)) = (r.pattern, find(&r.lean)) { if let Kind::Def(v, _) = decl(c).kind { for k in env().constants(v) { if let Kind::Ctor { .. } = decl(k).kind { rs.cons.insert(crate::base::item_name(k, "con"), c); } } } } }
    rs.pairs = find("PProd").is_some_and(|c| crate::base::twin(c).is_some());
    if find("PUnit").is_some_and(|c| crate::base::twin(c).is_some()) { rs.unit = [name("Unit"), name("Unit.unit")] }
    let _ = RULES.set(rs);
}

/// The names of the instances behind ⟦ ⟧ and ↥.
static COE: LazyLock<RwLock<Map<String, Arc<Vec<(Mode, String)>>>>> = LazyLock::new(Default::default);
fn spine(o: &Out, mut a: A) -> (A, Vec<(Mode, Sym, A)>) {
    let mut xs = vec![];
    loop { match o.n(a) { AN::App(f, x) => { xs.push((Mode::Explicit, 0, x)); a = f } AN::Named(f, m, l, x) => { xs.push((m, l, x)); a = f } _ => break } }
    xs.reverse();
    (a, xs)
}
fn put(o: &mut Out, f: A, xs: &[(Mode, Sym, A)]) -> A { xs.iter().fold(f, |f, x| o.mk(if x.0 == Mode::Explicit { AN::App(f, x.2) } else { AN::Named(f, x.0, x.1, x.2) })) }
/// The structure at the end of the type t.
fn structure(tr: &mut Tr, mut t: E) -> Option<Name> {
    for _ in 0..8 {
        while let Pi(_, b) = tr.cx.n(t) { t = b }
        let Const(c, ls) = tr.cx.n(tr.cx.head(t)) else { return None };
        if let Kind::Ind(_) = decl(c).kind { return Some(c) }
        t = tr.cx.const_value(c, ls)?;
        while let Lam(_, b) = tr.cx.n(t) { t = b }
    }
    None
}
/// The variables that a comparison with these types tells.
fn told(o: &Out, mut todo: Vec<A>) -> Set<V> {
    let mut r = Set::default();
    while let Some(a) = todo.pop() {
        let (h, xs) = spine(o, a);
        match o.n(h) {
            AN::Var(v) if xs.is_empty() => { r.insert(v); }
            AN::Global(g, _) if crate::names::names().constant(o.text(g)).is_some_and(|k| sealed(k) || matches!(decl(k).kind, Kind::Ind(_))) => todo.extend(xs.iter().map(|x| x.2)),
            _ => {}
        }
    }
    r
}
/// D.wrap or D.unwrap of seal.rs: the number of D's parameters, and which.
fn cast(c: Name) -> Option<(usize, bool)> {
    if !env().casts.contains(&c) { return None }
    let (d, w) = show(c).rsplit_once('.')?;
    matches!(w, "wrap" | "unwrap").then(|| Some((env().binders(decl(find(d)?).ty).len(), w == "unwrap")))?
}
/// The projection to the type of a bundled object.
pub fn typed(c: Name) -> bool {
    static ROWS: LazyLock<Set<Name>> = LazyLock::new(|| rows().iter().filter(|r| r.main.starts_with('↥')).filter_map(|r| find(&r.lean)).flat_map(|c| match decl(c).kind { Kind::Def(v, _) => env().constants(v), _ => vec![] }).filter(|&k| decl(k).proj.is_some() && env().former(decl(k).ty) == Some(true)).collect());
    carrier(c) || ROWS.contains(&c)
}
pub fn carrier(c: Name) -> bool { (decl(c).proj.is_some_and(|p| !p.class && p.params == 0) || env().bundled.contains(&c)) && env().binders(decl(c).ty).len() == 1 && decl(c).levels.len() == 1 && (show(c).ends_with(".carrier") || show(c).ends_with(".X")) && env().former(decl(c).ty) == Some(true) }
/// forget's level parameters, in the order of ConcreteCategory's
static FORGET: LazyLock<Vec<Name>> = LazyLock::new(|| {
    let (mut cx, k) = (crate::term::Cx::default(), named("CategoryTheory.ConcreteCategory"));
    let mut t = cx.import(decl(named("CategoryTheory.forget")).ty, &[], &[]);
    while let Pi(a, b) = cx.n(t) { if let Const(c, ls) = cx.n(cx.head(a)) { if c == k { return cx.ls(ls).iter().filter_map(|&l| if let LN::Param(u) = cx.ln(l) { Some(u) } else { None }).collect() } } t = b }
    vec![]
});
thread_local! { static FAMILY: std::cell::RefCell<Vec<(A, A, Vec<(V, String)>)>> = Default::default(); }
thread_local! { static STASH: std::cell::RefCell<Vec<(A, A, Vec<(V, String)>)>> = Default::default(); }
/// After an instance of FunLike, EquivLike or SetLike at a named type: the instances of CoeFun and CoeSort.
pub fn extra(tr: &mut Tr, item: ItemId, slots: &mut Vec<Slot>) {
    if rows().is_empty() || level::is_copy(item) || tr.open.is_none() { return }
    let elem = show(item) == "Set.Elem";
    let cast = cast(item);
    let carrier = carrier(item);
    if !decl(item).instance && !elem && !carrier && cast.is_none() { return }
    let Some(s) = if carrier || cast.is_some() { slots.first() } else { slots.last() }.filter(|s| s.abbrev || elem || carrier).cloned() else { return };
    let mut family = vec![];
    let Ok(more) = attempt(|| {
        let (c, ls) = tr.own(item);
        let (sig, t) = (tr.sig(item), tr.cx.const_type(c, ls));
        let (xs, r) = tr.open_sig(t, &sig);
        let mut out = vec![];
        let me = tr.cx.mk(Const(c, ls));
        // more: further binders; rule: the operator, and the term that it is written for
        let mut add = |tr: &mut Tr, end: &str, class: &str, n: usize, f: E, fields: &[(&str, A)], more: &[(E, &str)], rule: Option<(&str, A, Option<E>)>| {
            let (mut l, ty) = (tr.alev(f), tr.ty(f));
            if class == "CoeType" { l = if l == "1" { "0".into() } else { let Some(l) = l.strip_suffix(" + 1").filter(|l| !l.contains(' ')) else { return }; l.into() } }
            let mut bs = tr.binders(&xs[..n], &sig, &if elem { vec![false; n] } else { sig.takes.clone() }, true);
            for &(x, name) in more {
                let mut name = crate::names::names().param(name);
                while bs.iter().any(|b| b.name == name) { name.push('\'') }
                bs.push(Binder { mode: Mode::Implicit, name, var: tr.v(x, false), ty: tr.local_ty(x, false) });
            }
            for b in &mut bs { if b.mode == Mode::Explicit { b.mode = Mode::Implicit } }
            let labels: Vec<Sym> = fields.iter().map(|x| tr.l.o.sym(x.0)).collect();
            let (a, b) = (tr.l.o.list(&labels), tr.l.o.list(&fields.iter().map(|x| x.1).collect::<Vec<_>>()));
            let (result, body) = (tr.l.o.call(class, &l, &[ty]), tr.l.o.mk(AN::Record(a, b)));
            // what the type tells is not looked up
            let (mut told, mut said, mut todo) = (Set::default(), Set::default(), vec![(ty, true)]);
            while let Some((a, plain)) = todo.pop() {
                let (h, xs) = spine(&tr.l.o, a);
                match tr.l.o.n(h) {
                    AN::Var(v) if xs.is_empty() => { if plain { said.insert(v); } told.insert(v); }
                    AN::Global(g, _) => if let Some(k) = crate::names::names().constant(tr.l.o.text(g)).filter(|&k| sealed(k) || matches!(decl(k).kind, Kind::Ind(_))) { todo.extend(xs.iter().map(|x| (x.2, plain && !sealed(k)))) },
                    _ => {}
                }
            }
            for b in &mut bs { if told.contains(&b.var) && !said.contains(&b.var) { b.mode = Mode::Implicit } }
            let free = tr.l.o.variables(&[result, body]);
            if tr.l.vars.iter().any(|(k, v)| k.1 && free.contains(v) && !bs.iter().any(|b| b.var == *v)) { return }
            let name = format!("{}-{end}", crate::base::item_name(item, "main"));
            crate::names::names().part(&name, c);
            if let (Some((op, lhs, x)), None) = (rule, RULES.get()) {
                let (g, op) = (tr.l.o.global(&name, &s.levels.join(", ")), tr.l.o.global(op, &l));
                let (d, op) = (tr.at_vars(g, &bs), tr.l.o.named(op, Mode::Implicit, "F", ty));
                let mut rhs = tr.l.o.named(op, Mode::Inst, "d", d);
                let mut vars: Vec<(V, String)> = bs.iter().map(|b| (b.var, b.name.clone())).collect();
                if let Some(x) = x { let y = tr.var(x, false); rhs = tr.l.o.app(rhs, y); vars.push((tr.v(x, false), "x".into())) }
                vars.extend(tr.l.vars.iter().filter(|(k, v)| k.1 && !bs.iter().any(|b| b.var == **v)).map(|(_, v)| (*v, "c".to_string())));
                STASH.with_borrow_mut(|r| r.push((lhs, rhs, vars)));
            }
            out.push(Slot { name, lean: String::new(), kind: "def", levels: s.levels.clone(), binders: bs, result, body: Body::Term(body), abbrev: true, instance: true, unfolding: vec![], mutual: 0 });
        };
        if let Some((k, unwrap)) = cast {
            let (f, x) = (tr.cx.apps(me, &xs[..k]), tr.cx.apps(me, &xs[..=k]));
            let (from, to) = (tr.cx.local_type(xs[k]), tr.cx.infer(x));
            let (outer, inner) = if unwrap { (from, to) } else { (to, from) };
            let (a, b) = (tr.ty(inner), tr.val(f));
            add(tr, "cast", if unwrap { "Unwrap" } else { "Wrap" }, k, outer, &[("Inner", a), ("fn", b)], &[], Some((if unwrap { "⇓" } else { "⇑" }, b, None)));
            return out;
        }
        if carrier {
            let (k, e) = (xs.len() - 1, tr.cx.apps(me, &xs));
            let (f, b, v) = (tr.cx.local_type(xs[k]), tr.ty(e), tr.v(xs[k], false));
            let (g, lam) = (tr.own_global(item, "main"), tr.l.o.lam(v, b));
            let lhs = tr.at_vars(g, &s.binders[..s.binders.len() - 1]);
            add(tr, "type", "CoeType", k, f, &[("sort", lam)], &[], Some(("↥₁◌", lhs, None)));
            return out;
        }
        if elem {
            let (f, e) = (tr.cx.local_type(xs[1]), tr.cx.apps(me, &xs));
            let (b, v) = (tr.ty(e), tr.v(xs[1], false));
            let b = tr.l.o.lam(v, b);
            add(tr, "sort", "CoeSort", 1, f, &[("sort", b)], &[], None);
            return out;
        }
        let (h, ys) = tr.cx.spine(r);
        let Const(k, kl) = tr.cx.n(h) else { return out };
        let class = show(k);
        if class == "CategoryTheory.ConcreteCategory" && !matches!(tr.cx.n(tr.cx.head(ys[0])), Local(..)) {
            // C, its category, FC, CC, and the FunLike of FC X Y
            let (i, lv) = (tr.cx.apps(me, &xs), tr.cx.above(&[r, *xs.last().unwrap_or(&r)]));
            let (x, y) = (tr.cx.local(lv, ys[0], 0), tr.cx.local(lv + 1, ys[0], 0));
            let hom = tr.cx.mk(Const(named("CategoryTheory.ConcreteCategory.hom"), kl));
            let hom = tr.cx.apps(hom, &[&ys[..], &[i, x, y]].concat());
            let t = tr.cx.infer(hom);
            let Pi(dom, _) = tr.cx.n(t) else { return out };
            let f = tr.cx.local(lv + 2, dom, 0);
            let (fc, a, b, fl) = (tr.cx.beta(ys[2], &[x, y]), tr.cx.beta(ys[3], &[x]), tr.cx.beta(ys[3], &[y]), tr.cx.beta(ys[4], &[x, y]));
            let z = tr.cx.local(lv + 3, a, 0);
            let (arrow, fam, g) = (tr.cx.bind(Pi, &[z], b), tr.cx.bind(Lam, &[z], b), tr.cx.app(hom, f));
            let ls = [tr.cx.sort_of(fc), tr.cx.sort_of(a), tr.cx.sort_of(b)];
            let e = tr.cx.call("DFunLike.coe", &ls, &[fc, a, fam, fl, g]);
            // the families of codes and of FunLike that go with the instance
            let stem = tr.cx.head_const(ys[0]).map(|k| crate::base::item_name(k, "main")).filter(|k| crate::names::names().constant(&format!("{k}-hom_coded")).is_none_or(|o| o == c)).unwrap_or(s.name.clone());
            let (vx, vy, obj, flt) = (tr.v(x, false), tr.v(y, false), tr.ty(ys[0]), tr.cx.infer(fl));
            let coded = |tr: &mut Tr, t: E| { let (l, u) = (tr.alev(t), tr.ty(t)); (tr.l.o.call("Coded", &l, &[u]), tr.code(t)) };
            for (end, vs, (ty, body)) in [("hom_coded", &[vx, vy][..], coded(tr, fc)), ("carrier_coded", &[vx][..], coded(tr, a)), ("hom_fun_like", &[vx, vy][..], (tr.ty(flt), tr.val(fl)))] {
                let (name, result, body) = (format!("{stem}-{end}"), vs.iter().rev().fold(ty, |t, &v| tr.l.o.mk(AN::Pi(Mode::Explicit, v, obj, t))), tr.l.o.lams(vs, body));
                let mut bs = tr.binders(&xs, &sig, &sig.takes, true);
                for b in &mut bs { if b.mode == Mode::Explicit { b.mode = Mode::Implicit } }
                let free = tr.l.o.variables(&[result, body]);
                if tr.l.vars.iter().any(|(k, v)| k.1 && free.contains(v) && !bs.iter().any(|b| b.var == *v)) { continue }
                crate::names::names().part(&name, c);
                if RULES.get().is_none() { let g = tr.l.o.global(&name, &s.levels.join(", ")); let rhs = tr.at_vars(g, &bs); FAMILY.with_borrow_mut(|r| r.push((body, rhs, bs.iter().map(|b| (b.var, b.name.clone())).collect()))) }
                family.push(Slot { name, lean: String::new(), kind: "def", levels: s.levels.clone(), binders: bs, result, body: Body::Term(body), abbrev: true, instance: false, unfolding: vec![], mutual: 0 });
            }
            if let (Some(k), name) = (find("CategoryTheory.forget").filter(|&k| decl(k).module < decl(c).module), format!("{stem}-forget")) {
                let ls = tr.cx.ls(kl);
                let at: Vec<_> = decl(k).levels.iter().filter_map(|u| FORGET.iter().position(|p| p == u).map(|j| ls[j])).collect();
                if at.len() == decl(k).levels.len() && crate::names::names().constant(&name).is_none_or(|o| o == c) {
                    let e = tr.cx.konst(k, &at);
                    let e = tr.cx.apps(e, &[&ys[..], &[i]].concat());
                    let t = tr.cx.infer(e);
                    let (result, body, mut bs) = (tr.ty(t), tr.val(e), tr.binders(&xs, &sig, &sig.takes, false));
                    let free = tr.l.o.variables(&[result, body]);
                    if !tr.l.vars.iter().any(|(k, v)| k.1 && free.contains(v) && !bs.iter().any(|b| b.var == *v)) {
                        for b in &mut bs { if b.mode == Mode::Implicit && matches!(tr.l.o.n(b.ty), AN::Univ(_)) { b.mode = Mode::Explicit } }
                        crate::names::names().part(&name, c);
                        if RULES.get().is_none() { let g = tr.l.o.global(&name, &s.levels.join(", ")); let rhs = tr.at_vars(g, &bs); STASH.with_borrow_mut(|r| r.push((body, rhs, bs.iter().map(|b| (b.var, b.name.clone())).collect()))) }
                        family.push(Slot { name, lean: String::new(), kind: "def", levels: s.levels.clone(), binders: bs, result, body: Body::Term(body), abbrev: true, instance: false, unfolding: vec![], mutual: 0 });
                    }
                }
            }
            if tr.alev(arrow) != tr.alev(dom) { return out }
            let (a, b, v) = (tr.ty(arrow), tr.val(e), tr.v(f, false));
            let lam = tr.l.o.lam(v, b);
            add(tr, "coe", "CoeFun", xs.len(), dom, &[("Arrow", a), ("fn", lam)], &[(x, "X"), (y, "Y")], Some(("⟦◌⟧", b, Some(f))));
            return out;
        }
        if !matches!(class, "DFunLike" | "FunLike" | "EquivLike" | "SetLike") || tr.cx.head_const(ys[0]).is_none() { return out }
        let (i, kl, lv) = (tr.cx.apps(me, &xs), tr.cx.ls(kl), tr.cx.above(&[r, *xs.last().unwrap_or(&r)]));
        let n = xs.len();
        let x = tr.cx.local(lv + 1, ys[1], 0);
        let (arrow, f) = match class {
            "SetLike" => (tr.cx.call("Set", &kl[1..], &[ys[1]]), tr.cx.call("SetLike.coe", &kl, &[ys[0], ys[1], i])),
            "DFunLike" => { let b = tr.cx.beta(ys[2], &[x]); (tr.cx.bind(Pi, &[x], b), tr.cx.call("DFunLike.coe", &kl, &[ys[0], ys[1], ys[2], i])) }
            "FunLike" => { let b = tr.cx.bind(Lam, &[x], ys[2]); (tr.cx.bind(Pi, &[x], ys[2]), tr.cx.call("DFunLike.coe", &kl, &[ys[0], ys[1], b, i])) }
            _ => {
                let to = named("EquivLike.toFunLike");
                let (ps, mut t) = (decl(to).levels.clone(), tr.cx.import(decl(to).ty, &[], &[]));
                let mut ls = kl.clone();
                for &l in &kl { let Pi(a, b) = tr.cx.n(t) else { return out }; let Sort(u) = tr.cx.n(a) else { return out }; let LN::Param(u) = tr.cx.ln(u) else { return out }; ls[ps.iter().position(|&p| p == u).unwrap()] = l; t = b }
                let (i, b) = (tr.cx.call("EquivLike.toFunLike", &ls, &[ys[0], ys[1], ys[2], i]), tr.cx.bind(Lam, &[x], ys[2]));
                (tr.cx.bind(Pi, &[x], ys[2]), tr.cx.call("DFunLike.coe", &kl, &[ys[0], ys[1], b, i]))
            }
        };
        if tr.alev(arrow) != tr.alev(ys[0]) || tr.cx.is_prop(arrow) { return out }
        let (a, b) = (tr.ty(arrow), tr.val(f));
        add(tr, "coe", "CoeFun", n, ys[0], &[("Arrow", a), ("fn", b)], &[], None);
        if class == "SetLike" {
            let s = tr.cx.local(lv, ys[0], 0);
            let m = tr.cx.call("SetLike.instMembership", &kl, &[ys[0], ys[1], i]);
            let p = tr.cx.call("Membership.mem", &[kl[1], kl[0]], &[ys[1], ys[0], m, s, x]);
            let (p, up) = (tr.cx.bind(Lam, &[x], p), tr.cx.lsucc(kl[1]));
            let t = tr.cx.call("Subtype", &[up], &[ys[1], p]);
            let (b, v) = (tr.ty(t), tr.v(s, false));
            let b = tr.l.o.lam(v, b);
            add(tr, "sort", "CoeSort", n, ys[0], &[("sort", b)], &[], None);
        }
        out
    }) else { return };
    slots.extend(family);
    for s in more { if !COE.read().unwrap().contains_key(&s.name) { COE.write().unwrap().insert(s.name.clone(), Arc::new(s.binders.iter().map(|b| (b.mode, b.name.clone())).collect())); } slots.push(s) }
}

#[derive(Clone)]
struct M { vals: Vec<A>, lv: Vec<Option<String>>, bound: Vec<(V, V)>, raw: bool, /** variables in places that are passed over */ lost: Vec<V> }
struct Note<'a> { tr: &'a mut Tr, rs: &'static Rules, pos: u32, me: String, done: Map<A, A>, by: Map<Sym, &'static [Rule]>, mk: Map<String, ItemId>, free: Map<(A, V), bool>, numeric: Map<A, bool>, /** what unfolds here */ line: Vec<String>, /** the types whose codes the signature binds */ coded: Set<V>, implicit: Set<V>, locals: Map<V, E> }
impl Note<'_> {
    fn o(&mut self) -> &mut Out { &mut self.tr.l.o }
    fn text(&self, s: Sym) -> &str { self.tr.l.o.text(s) }
    fn free(&mut self, a: A, v: V) -> bool {
        let o = &self.tr.l.o;
        if a == NONE || o.depth(a) < o.vars[v as usize].depth { return false }
        let n = o.n(a);
        match n {
            AN::Var(w) => return w == v,
            AN::Lam(w, _) if w == v => return false,
            AN::Pi(_, w, t, _) | AN::Sigma(w, t, _) | AN::TLam(w, t, _) if w == v => return self.free(t, v),
            _ => {}
        }
        if let Some(&r) = self.free.get(&(a, v)) { return r }
        let mut xs = vec![];
        o.parts(n, |x| xs.push(x));
        let r = xs.into_iter().any(|x| self.free(x, v));
        self.free.insert((a, v), r);
        r
    }
    /// The structure of which a is a value, if that is plain to see.
    fn kind(&mut self, a: A) -> Option<Name> {
        if self.locals.is_empty() { self.locals = self.tr.l.vars.iter().filter(|(k, _)| !k.1).map(|(k, &v)| (v, k.0)).collect() }
        let t = match self.tr.l.o.n(spine(&self.tr.l.o, a).0) {
            AN::Var(v) => self.tr.cx.local_type(*self.locals.get(&v)?),
            AN::Global(g, _) => { let c = crate::names::names().constant(self.text(g))?; self.tr.cx.import(decl(c).ty, &[], &[]) }
            AN::Proj(x, l) => {
                let s = self.kind(x)?;
                let (i, Kind::Ind(d)) = (crate::base::labels(s).iter().position(|f| f == self.text(l))?, &decl(s).kind) else { return None };
                let mut t = self.tr.cx.import(decl(d.ctors[0]).ty, &[], &[]);
                for _ in 0..d.params + i { let Pi(_, b) = self.tr.cx.n(t) else { return None }; t = b }
                let Pi(t, _) = self.tr.cx.n(t) else { return None };
                t
            }
            _ => return None,
        };
        structure(self.tr, t)
    }
    fn numeric(&mut self, a: A) -> bool {
        if let Some(&r) = self.numeric.get(&a) { return r }
        let (h, xs) = spine(self.o(), a);
        let r = match self.tr.l.o.n(h) {
            AN::Nat(_) => true,
            AN::Global(g, _) => self.rs.ops.contains(self.text(g)) && xs.iter().any(|x| x.0 == Mode::Explicit) && xs.iter().all(|x| x.0 != Mode::Explicit || self.numeric(x.2)),
            _ => false,
        };
        self.numeric.insert(a, r);
        r
    }
    fn level(r: &Rule, p: &str, l: &str, m: &mut M) {
        if let Some(i) = r.levels.iter().position(|x| x == p) { m.lv[i].get_or_insert(l.into()); }
        else if let (Some((x, "1")), "1") = (p.split_once(" + "), l) { Self::level(r, x, "0", m) }
        else if let (Some((x, k)), Some((y, j))) = (p.split_once(" + "), l.split_once(" + ")) { if k == j && !l.contains('⊔') { Self::level(r, x, y, m) } }
    }
    /// soft: the place is implicit, so that the types make it right.
    fn fits(&mut self, r: &Rule, p: &Pat, a: A, m: &mut M, soft: bool, root: bool) -> bool {
        let n = self.tr.l.o.n(a);
        match (p, n) {
            (&Pat::Var(i), _) => {
                if m.vals[i] != NONE { if let (true, AN::Var(v)) = (m.vals[i] != a, n) { m.lost.push(v) } return soft || m.vals[i] == a }
                if m.bound.clone().iter().any(|b| self.free(a, b.1)) { return false }
                m.vals[i] = a;
                true
            }
            (_, AN::Ann(_, e)) => self.fits(r, p, e, m, soft, root),
            (Pat::Global(..) | Pat::Named(..) | Pat::Proj(..), AN::Lam(v, b)) => match self.tr.l.o.n(b) { AN::App(f, x) if self.tr.l.o.n(x) == AN::Var(v) && !self.free(f, v) => self.fits(r, p, f, m, soft, false), _ => false },
            (Pat::Bound(k), AN::Var(v)) => m.bound.iter().rev().find(|b| b.0 == *k).is_some_and(|b| b.1 == v),
            (Pat::Lam(k, _, b), AN::Lam(v, x) | AN::TLam(v, _, x)) => { m.bound.push((*k, v)); let ok = self.fits(r, b, x, m, false, false); m.bound.pop(); ok }
            (Pat::Pi(k, _, t, b), AN::Pi(_, v, u, x)) | (Pat::Sigma(k, _, t, b), AN::Sigma(v, u, x)) => {
                if !self.fits(r, t, u, m, false, false) { return false }
                m.bound.push((*k, v)); let ok = self.fits(r, b, x, m, false, false); m.bound.pop(); ok
            }
            (Pat::Proj(x, l), AN::Proj(y, k)) => {
                if l != self.text(k) { return false }
                // two records may have one label
                if let &Pat::Var(i) = &**x { if let Some(&Some(s)) = r.kinds.get(i) { if self.kind(y).map_or(show(s) == "CategoryTheory.Bicategory", |t| t != s) { return false } } }
                self.fits(r, x, y, m, false, false)
            }
            (Pat::Univ(l), AN::Univ(k)) => { Self::level(r, l, self.text(k), m); true }
            (Pat::Nat(x), AN::Nat(k)) => *x == self.tr.l.o.nats[k as usize],
            (Pat::Global(g, ls), AN::Global(h, l)) => { if g != self.text(h) { return false } for (p, l) in ls.iter().zip(self.text(l).split(", ")) { Self::level(r, p, l, m) } true }
            (Pat::App(..) | Pat::Named(..), _) => {
                let (h, ps) = p.spine();
                if let (&Pat::Var(i), true) = (h, ps.iter().all(|x| matches!(x.2, Pat::Bound(_)))) {
                    let vs: Vec<V> = ps.iter().filter_map(|x| { let Pat::Bound(k) = x.2 else { return None }; m.bound.iter().rev().find(|b| b.0 == *k).map(|b| b.1) }).collect();
                    let (mut k, mut b) = (vs.len(), a);
                    while k > 0 { match self.tr.l.o.n(b) { AN::App(g, x) if self.tr.l.o.n(x) == AN::Var(vs[k - 1]) && !self.free(g, vs[k - 1]) => { b = g; k -= 1 } _ => break } }
                    let f = self.o().lams(&vs[..k], b);
                    if m.vals[i] != NONE { let xs: Vec<A> = vs.iter().map(|&v| self.o().var(v)).collect(); return soft || m.vals[i] == f || self.o().apps(m.vals[i], &xs) == a }
                    if m.bound.clone().iter().any(|b| !vs.contains(&b.1) && self.free(a, b.1)) { return false }
                    m.vals[i] = f;
                    return true;
                }
                let (g, xs) = spine(self.o(), a);
                if xs.len() != ps.len() || ps.iter().zip(&xs).any(|(p, x)| p.0 != x.0) || !self.fits(r, h, g, m, false, false) { return false }
                for (p, x) in ps.iter().zip(&xs) { if p.0 == Mode::Explicit && !self.fits(r, p.2, x.2, m, false, false) { return false } }
                for (p, x) in ps.iter().zip(&xs).rev() {
                    if p.0 == Mode::Explicit { continue }
                    if root && !r.lenient && !(r.soft && p.0 == Mode::Implicit) || matches!(p.2, Pat::Var(_)) || matches!(p.2.spine().0, Pat::Global(g, _) if *g == r.must) { if !self.fits(r, p.2, x.2, m, true, false) { return false } continue }
                    let was = m.clone();
                    if !self.fits(r, p.2, x.2, m, true, false) { *m = was; if let AN::Var(v) = self.tr.l.o.n(x.2) { m.lost.push(v) } }
                }
                true
            }
            _ => false,
        }
    }
    fn levels(r: &Rule, m: &M, ls: &[String]) -> String {
        let mut out = vec![];
        for l in ls {
            let mut s = String::new();
            for w in l.split_inclusive([' ', '(', ')']) {
                let x = w.trim_end_matches([' ', '(', ')']);
                match r.levels.iter().position(|p| p == x) {
                    Some(i) => { let Some(v) = &m.lv[i] else { return String::new() }; if v.contains(' ') && x != l { s += &format!("({v})") } else { s += v } s += &w[x.len()..] }
                    None => s += w,
                }
            }
            out.push(s)
        }
        out.join(", ")
    }
    /// ⌜ c ⌝ for the category x on c, if its levels allow that.
    fn category(&mut self, v: &str, u: &str, c: A, exact: A) -> A {
        let (h, xs) = spine(self.o(), exact);
        if let AN::Global(g, _) = self.tr.l.o.n(h) { let rules = self.rules(g, false); if let Some(r) = self.rule(rules, h, &xs, 2) { return r } }
        let x = self.go(exact);
        let name = if u == v { "⌜◌⌝ₛ" } else if u == format!("{v} + 1") && !v.contains(' ') || (v, u) == ("0", "1") { "⌜◌⌝" } else { return x };
        let Some(at) = crate::names::names().constant(name).filter(|&at| self.rs.pos[at as usize] < self.pos && !matches!(self.tr.l.o.n(x), AN::Var(_))) else { return x };
        self.tr.l.used.insert((at, "main"));
        let g = self.o().call(name, v, &[c]);
        self.o().named(g, Mode::Inst, "i", x)
    }
    fn build(&mut self, r: &Rule, p: &Pat, m: &mut M) -> Option<A> {
        let bind = |s: &mut Self, m: &mut M, k: V, h: &str| { let d = m.vals.iter().map(|&x| if x == NONE { 0 } else { s.tr.l.o.depth(x) }).max().unwrap_or(0) + 2 + m.bound.len() as u32; let v = s.o().new_var(h, d); m.bound.push((k, v)); v };
        Some(match p {
            &Pat::Var(i) => { if m.vals[i] == NONE { return None } if m.raw { m.vals[i] } else { self.go(m.vals[i]) } }
            Pat::Bound(k) => { let v = m.bound.iter().rev().find(|b| b.0 == *k)?.1; self.o().var(v) }
            Pat::Global(g, ls) => { let l = Self::levels(r, m, ls); if let Some(c) = crate::names::names().constant(g) { self.tr.l.used.insert((c, "main")); } self.o().global(g, &l) }
            Pat::App(f, p) => {
                let plain = !m.raw && matches!(p.spine().0, Pat::Global(g, _) if crate::names::names().constant(g).and_then(row).is_none());
                let f = self.build(r, f, m)?;
                let mut x = if plain { m.raw = true; let x = self.build(r, p, m); m.raw = false; self.go(x?) } else { self.build(r, p, m)? };
                if let (Some((i, t)), false) = (r.wrap.iter().find(|w| matches!(**p, Pat::Var(i) if i == w.0)), m.raw) {
                    let Some(t) = self.build(r, t, m) else { let x = self.category("", "-", NONE, m.vals[*i]); return Some(self.o().app(f, x)) };
                    if let AN::App(g, c) = self.tr.l.o.n(t) { if let AN::Global(_, l) = self.tr.l.o.n(g) {
                        let l = self.text(l).to_string();
                        let (v, u) = l.split_once(", ").map_or(("", "-"), |x| (x.1, x.0));
                        x = self.category(v, u, c, m.vals[*i])
                    } }
                }
                self.o().app(f, x)
            }
            Pat::Named(f, k, _, x) if matches!(**x, Pat::Var(i) if m.vals[i] == NONE && (r.lhs.count(i) == 0 || r.vars[i].starts_with('c') && r.vars.iter().any(|v| *v == r.vars[i][1..]))) => {
                // a code that is left to the look-up must be in scope
                let Pat::Var(i) = **x else { unreachable!() };
                if let (Mode::Inst, Some(t)) = (k, r.vars.iter().position(|v| r.vars[i].strip_prefix('c') == Some(v))) { if matches!(self.tr.l.o.n(m.vals[t].min(self.tr.l.o.nodes.len() as A - 1)), AN::Var(v) if !self.coded.contains(&v)) { return None } }
                self.build(r, f, m)?
            }
            Pat::Named(f, Mode::Implicit, l, x) if !m.raw && !matches!(**x, Pat::Var(_)) => {
                let f = self.build(r, f, m)?;
                m.raw = true; let x = self.build(r, x, m); m.raw = false;
                let x = self.go(x?);
                self.o().named(f, Mode::Implicit, l, x)
            }
            Pat::Named(f, k, l, x) => { let (f, x) = (self.build(r, f, m)?, self.build(r, x, m)?); self.o().named(f, *k, l, x) }
            Pat::Lam(k, h, b) => { let v = bind(self, m, *k, h); let b = self.build(r, b, m)?; m.bound.pop(); self.o().lam(v, b) }
            Pat::Pi(k, h, t, b) => { let t = self.build(r, t, m)?; let v = bind(self, m, *k, h); let b = self.build(r, b, m)?; m.bound.pop(); self.o().mk(AN::Pi(Mode::Explicit, v, t, b)) }
            Pat::Sigma(k, h, t, b) => { let t = self.build(r, t, m)?; let v = bind(self, m, *k, h); let b = self.build(r, b, m)?; m.bound.pop(); self.o().mk(AN::Sigma(v, t, b)) }
            Pat::Proj(x, l) => { let x = self.build(r, x, m)?; self.o().proj(x, l) }
            Pat::Univ(l) => { let l = Self::levels(r, m, std::slice::from_ref(l)); if l.is_empty() { return None } self.o().univ(&l) }
            Pat::Nat(k) => self.o().nat(k.clone()),
        })
    }

    /// The first row that fits the head of a, applied.
    fn rule(&mut self, rules: &'static [Rule], h: A, xs: &[(Mode, Sym, A)], checked: u8) -> Option<A> {
        for r in rules {
            if r.checked != checked || r.pos >= self.pos { continue }
            let n = r.lhs.spine().1.len();
            if xs.len() < n + r.need || xs[n..].iter().any(|x| x.0 != Mode::Explicit) { continue }
            if self.line.contains(&r.at) {
                // The type unfolds: no look-up finds the instance, and the cast is idle.
                let Some(unwrap) = r.cast else { continue };
                let x = self.go(xs[n].2);
                let ys: Vec<_> = xs.iter().map(|x| (x.0, x.1, self.go(x.2))).collect();
                if unwrap && self.tr.l.o.inferable(x) { return Some(put(self.o(), x, &ys[n + 1..])) }
                let f = put(self.o(), h, &ys);
                if xs.len() == n + 1 { self.o().alts.insert(f, x); }
                return Some(f);
            }
            let a = put(self.o(), h, &xs[..n]);
            let mut m = M { vals: vec![NONE; r.vars.len()], lv: vec![None; r.levels.len()], bound: vec![], raw: false, lost: vec![] };
            if !self.fits(r, &r.lhs, a, &mut m, false, true) { continue }
            // an implicit binder of the signature may be told by such a place alone
            if m.lost.iter().any(|&v| self.implicit.contains(&v) && !m.vals.iter().any(|&x| self.free(x, v))) { continue }
            let at = |i: usize| if m.vals[i] != NONE { m.vals[i] } else { a };
            if r.num.is_some_and(|i| !self.numeric(at(i))) || r.lit.is_some_and(|i| !matches!(self.tr.l.o.n(at(i)), AN::Nat(_))) { continue }
            if let Some((i, names)) = &r.head { let t = spine(&self.tr.l.o, at(*i)).0; if !matches!(self.tr.l.o.n(t), AN::Global(g, _) if names.iter().any(|x| x == self.text(g))) { continue } }
            if r.novar.is_some_and(|i| matches!(self.tr.l.o.n(at(i)), AN::Var(_))) { continue }
            if r.var.is_some_and(|i| !matches!(self.tr.l.o.n(spine(&self.tr.l.o, at(i)).0), AN::Var(_))) { continue }
            if let (true, Pat::Global(_, ls), AN::Global(_, l)) = (r.strict, r.lhs.spine().0, self.tr.l.o.n(h)) { if Self::levels(r, &m, ls) != self.text(l) { continue } }
            let Some(mut f) = self.build(r, &r.rhs, &mut m) else { continue };
            if xs.len() > n && !self.tr.l.o.inferable(f) { continue }
            if let AN::Nat(_) = self.tr.l.o.n(f) { let t = self.o().global("ℕ", ""); f = self.o().mk(AN::Ann(t, f)) }
            if let Some(c) = r.item { self.tr.l.used.insert((c, "main")); }
            for x in &xs[n..] { let y = self.go(x.2); f = self.o().app(f, y) }
            if r.cast.is_some() { let ys: Vec<_> = xs.iter().map(|x| (x.0, x.1, self.go(x.2))).collect(); let p = put(self.o(), h, &ys); self.o().shown.insert(f, p); }
            return Some(f);
        }
        None
    }
    /// The instance i with this ending, at the same arguments.
    fn twin(&mut self, i: A, end: &str) -> Option<A> {
        let (h, xs) = spine(self.o(), i);
        let AN::Global(g, l) = self.tr.l.o.n(h) else { return None };
        if self.text(g) == self.rs.funlike[2] { return self.twin(xs.last()?.2, end) }
        let name = format!("{}-{end}", self.text(g));
        if name == self.me { return None }
        let bs = COE.read().unwrap().get(&name).cloned().filter(|bs| bs.len() == xs.len())?;
        let s = self.o().sym(&name);
        let mut f = self.o().mk(AN::Global(s, l));
        for (x, b) in xs.iter().zip(bs.iter()) { let y = self.go(x.2); f = self.o().named(f, b.0, &b.1, y) }
        Some(f)
    }
    fn unfolds(&self, t: A) -> bool { matches!(self.tr.l.o.n(spine(&self.tr.l.o, t).0), AN::Global(g, _) if self.line.iter().any(|x| x == self.text(g))) }
    fn through(&mut self, op: &str, l: &str, ty: A, d: A, rest: &[A]) -> A {
        let (ty, f) = (self.go(ty), self.o().global(op, l));
        let f = self.o().named(f, Mode::Implicit, "F", ty);
        let mut f = self.o().named(f, Mode::Inst, "d", d);
        for &x in rest { let y = self.go(x); f = self.o().app(f, y) }
        f
    }
    fn special(&mut self, g: &str, l: &str, xs: &[(Mode, Sym, A)]) -> Option<A> {
        let ex: Vec<A> = xs.iter().filter(|x| x.0 == Mode::Explicit).map(|x| x.2).collect();
        let first = l.split(", ").next().unwrap();
        match (g, xs.len()) {
            ("U-mk", 2) => { let (a, c) = (self.go(ex[0]), self.go(ex[1])); let f = self.o().call("⟨◌⟩", l, &[a]); Some(self.o().named(f, Mode::Inst, "c", c)) }
            ("∥◌∥₁", 1) => {
                let AN::Sigma(v, a, b) = self.tr.l.o.n(ex[0]) else { return None };
                if v == 0 { return None }
                let (a, b, f) = (self.go(a), self.go(b), self.o().global("∃", ""));
                let (f, p) = (self.o().named(f, Mode::Implicit, "α", a), self.o().lam(v, b));
                Some(self.o().app(f, p))
            }
            ("El", 1) => {
                let y = self.go(ex[0]);
                let (h, ys) = spine(self.o(), y);
                if let AN::Global(k, l) = self.tr.l.o.n(h) { 
                    let boxed = match self.text(k) { "◌≡ᵖ◌" => "◌≐◌", "◌≢ᵖ◌" => "◌≭◌", "◌↔ᵖ◌" => "◌⟺◌", _ => "" };
                    if !boxed.is_empty() { let l = self.text(l).to_string(); let f = self.o().global(boxed, &l); return Some(put(self.o(), f, &ys)) }
                }
                if let AN::Global(k, l) = self.tr.l.o.n(h) { if matches!(self.text(k), "◌≤ᵖ◌" | "◌<ᵖ◌" | "◌≥ᵖ◌" | "◌>ᵖ◌" | "◌∣ᵖ◌" | "◌∈ᵖ◌" | "◌⊆ₗᵖ◌" | "◌⊂ₗᵖ◌") {
                    let (k, l) = (self.text(k).replace('ᵖ', ""), self.text(l).to_string());
                    let f = self.o().global(&k, &l);
                    return Some(put(self.o(), f, &ys));
                } }
                let (h, ys) = spine(self.o(), ex[0]);
                let AN::Global(k, l) = self.tr.l.o.n(h) else { return None };
                let (k, l) = (self.text(k).to_string(), self.text(l).to_string());
                let item = self.tr.l.used.iter().find(|u| u.1 == "code" && light(level::item_mask(u.0).0) && crate::base::item_name(u.0, "code") == k)?.0;
                let form = crate::base::item_name(item, "form");
                if form == self.me || k == self.me { return None }
                let y = self.go(ex[0]);
                if spine(self.o(), y).0 != h { return None }
                let (f, ys) = (self.o().global(&form, &l), ys.iter().map(|x| (x.0, x.1, self.go(x.2))).collect::<Vec<_>>());
                self.tr.l.used.insert((item, "form"));
                Some(put(self.o(), f, &ys))
            }
            (_, 0) if g == self.rs.unit[0] => Some(self.o().global("Unit", "0")),
            (_, 0) if g == self.rs.unit[1] => Some(self.o().global("tt", "0")),
            ("PProd" | "MProd", 2) if self.rs.pairs => { let (a, b, v) = (self.go(ex[0]), self.go(ex[1]), self.o().blank()); Some(self.o().mk(AN::Sigma(v, a, b))) }
            ("Prod", 2) => { let (a, b, v) = (self.go(ex[0]), self.go(ex[1]), self.o().blank()); Some(self.o().mk(AN::Sigma(v, a, b))) }
            _ if g == self.rs.funlike[0] || g == self.rs.funlike[1] => {
                let i = xs.iter().rfind(|x| x.0 == Mode::Inst)?.2;
                if self.unfolds(xs[0].2) { return None }
                if let Some(d) = self.twin(i, "coe") { return Some(self.through("⟦◌⟧", first, xs[0].2, d, &ex)) }
                None
            }
            _ if l.is_empty() && ex.len() == xs.len() && self.rs.cons.contains_key(g) => {
                let op = pattern(self.tr, g).filter(|op| op.matches('◌').count() == ex.len())?;
                let ys: Vec<A> = ex.iter().map(|&x| self.go(x)).collect();
                Some(self.o().call(op, "", &ys))
            }
            _ if g == self.rs.funlike[4] && ex.len() == 1 && !self.line.iter().any(|x| x == "Set") && self.me != format!("{g}-sort") && COE.read().unwrap().contains_key(&format!("{g}-sort")) => {
                let (a, d) = (self.go(xs[0].2), self.o().global(&format!("{g}-sort"), l));
                let label = self.text(xs[0].1).to_string();
                let (d, t) = (self.o().named(d, Mode::Implicit, &label, a), self.o().call("Set", l, &[xs[0].2]));
                Some(self.through("↥◌", l, t, d, &ex))
            }
            _ if g == self.rs.funlike[5] && ex.len() == 1 => {
                let AN::Lam(v, b) = self.tr.l.o.n(ex[0]) else { return None };
                let (h, ys) = spine(self.o(), b);
                if !matches!(self.tr.l.o.n(h), AN::Global(k, _) if self.text(k) == "Membership-memᵖ") || ys.len() != 5 || self.tr.l.o.n(ys[4].2) != AN::Var(v) || self.free(ys[3].2, v) { return None }
                let (k, zs) = spine(self.o(), ys[2].2);
                let AN::Global(k, _) = self.tr.l.o.n(k) else { return None };
                if show(crate::names::names().constant(self.text(k))?) != "SetLike.instMembership" { return None }
                if self.unfolds(ys[1].2) { return None }
                let d = self.twin(zs.last()?.2, "sort")?;
                Some(self.through("↥◌", l, ys[1].2, d, &[ys[3].2]))
            }
            _ => None,
        }
    }
    /// The literal that may stand for a constructor's call where the type is known.
    fn literal(&mut self, g: &str, xs: &[(Mode, Sym, A)]) -> Option<A> {
        if g == self.rs.funlike[3] && xs.len() == 4 { return Some(self.o().tuple(&[xs[2].2, xs[3].2])) }
        let item = *self.mk.get(g)?;
        let (c, z) = level::item_mask(item);
        let Kind::Ctor { ind, fields, .. } = decl(c).kind else { return None };
        let sig = self.tr.sig(item);
        if sig.res != Res::Data || xs.len() != sig.params.len() + sig.takes.iter().filter(|x| **x).count() { return None }
        if fields == 2 && crate::base::field_label(level::item(ind, z), 0) == "0" && crate::base::made(level::item(ind, z)).is_none() { return Some(self.o().tuple(&[xs[xs.len() - 2].2, xs[xs.len() - 1].2])) }
        if !decl(ind).class && (fields < 2 || matches!(show(ind), "Subtype" | "Fin" | "Sigma" | "PSigma" | "PProd" | "Prod" | "Complex" | "Rat")) { return None }
        let ty = level::item(ind, z);
        if crate::base::made(ty).is_some() { return None }
        let labels: Vec<Sym> = (0..fields).map(|i| { let l = crate::base::field_label(ty, i); self.o().sym(&l) }).collect();
        let vals: Vec<A> = xs[xs.len() - fields..].iter().map(|x| x.2).collect();
        let (a, b) = (self.o().list(&labels), self.o().list(&vals));
        Some(self.o().mk(AN::Record(a, b)))
    }
    /// 𝟘, 𝟙 and # n at ℕ, by an instance that computes
    fn natural(&mut self, a: A) -> Option<A> {
        let (h, xs) = spine(self.o(), a);
        let (AN::Global(g, _), AN::Global(t, _)) = (self.tr.l.o.n(h), self.tr.l.o.n(xs.first()?.2)) else { return None };
        if self.text(t) != "ℕ" || xs.len() < 2 || self.tr.l.o.depth(xs[1].2) > 0 { return None }
        let n = match (self.text(g), xs.len()) { ("𝟘", 2) => self.o().nat(Big::of(0)), ("𝟙", 2) => self.o().nat(Big::of(1)), ("#◌" | "#⟨◌⟩", 3) if matches!(self.tr.l.o.n(xs[2].2), AN::Nat(_)) => xs[2].2, _ => return None };
        Some(self.o().mk(AN::Ann(xs[0].2, n)))
    }
    /// ∀ᵖ λ x. ∀ᵖ λ y. p as ∀₂ᵖ λ x y. p
    fn join(&mut self, a: A) -> Option<A> {
        let one = |s: &Self, a: A| { let o = &s.tr.l.o; let AN::App(f, p) = o.n(a) else { return None }; let (AN::Named(g, _, _, t), AN::Lam(v, b)) = (o.n(f), o.n(p)) else { return None }; let AN::Global(g, _) = o.n(g) else { return None }; Some((g, v, t, b)) };
        let (g, v, t, b) = one(self, a)?;
        let names: &[&str] = match self.text(g) { "∀ᵖ" => &["∀ᵖ", "∀₂ᵖ", "∀₃ᵖ", "∀₄ᵖ", "∀₅ᵖ", "∀₆ᵖ"], "∃ᵖ" => &["∃ᵖ", "∃₂ᵖ", "∃₃ᵖ", "∃₄ᵖ"], "∃" => &["∃", "∃₂", "∃₃", "∃₄"], _ => return None };
        let (k, rest) = match one(self, b) {
            Some((h, w, u, c)) if h == g => (0, self.o().mk(AN::TLam(w, u, c))),
            _ => { let AN::App(f, p) = self.tr.l.o.n(b) else { return None }; let AN::Global(h, _) = self.tr.l.o.n(f) else { return None }; (names[1..].iter().position(|x| *x == self.text(h))? + 1, p) }
        };
        let p = self.o().mk(AN::TLam(v, t, rest));
        Some(self.o().call(names.get(k + 1)?, "", &[p]))
    }
    fn families(&mut self, xs: &mut [(Mode, Sym, A)]) {
        for i in 0..xs.len() {
            let AN::Global(g, _) = self.tr.l.o.n(spine(&self.tr.l.o, xs[i].2).0) else { continue };
            let Some(rules) = self.rs.family.get(self.text(g)).filter(|_| xs[i].0 != Mode::Explicit) else { continue };
            let h = self.o().global("", "");
            for k in (i.saturating_sub(5)..i).filter(|&k| xs[k].0 == Mode::Inst).collect::<Vec<_>>() {
                if let Some(r) = self.rule(rules, h, &[(Mode::Explicit, 0, xs[i].2), (Mode::Explicit, 0, xs[k].2)], 0) { self.done.insert(r, r); xs[k].2 = r }
            }
        }
    }
    fn rules(&mut self, s: Sym, dot: bool) -> &'static [Rule] {
        let k = s * 2 + dot as u32;
        if let Some(r) = self.by.get(&k) { return r }
        let r = if dot { self.rs.by.get(&format!(".{}", self.text(s))) } else { self.rs.by.get(self.text(s)) }.map_or(&[][..], |v| &v[..]);
        self.by.insert(k, r);
        r
    }
    fn list(&mut self, l: List) -> List { let xs: Vec<A> = self.tr.l.o.lists[l as usize].clone().into_iter().map(|x| self.go(x)).collect(); self.o().list(&xs) }
    fn go(&mut self, a: A) -> A {
        if a == NONE { return a }
        if let Some(&r) = self.done.get(&a) { return r }
        deep();
        let n = match self.tr.l.o.n(a) {
            AN::Global(..) | AN::App(..) | AN::Named(..) | AN::Proj(..) => {
                let (h, mut xs) = spine(self.o(), a);
                let hn = self.tr.l.o.n(h);
                if xs.len() > 5 { self.families(&mut xs) }
                let rules = match hn { AN::Global(g, _) => self.rules(g, false), AN::Proj(_, l) => self.rules(l, true), _ => &[] };
                let mut r = self.rule(rules, h, &xs, 0);
                if let (None, AN::Global(g, l)) = (r, hn) { let (g, l) = (self.text(g).to_string(), self.text(l).to_string()); r = self.special(&g, &l, &xs) }
                let r = r.unwrap_or_else(|| {
                    let f = match hn { AN::Global(..) => h, AN::Proj(x, l) => { let x = self.go(x); self.o().mk(AN::Proj(x, l)) } _ => self.go(h) };
                    let f = if self.tr.l.o.inferable(f) { f } else { h };
                    let mut ys: Vec<_> = xs.iter().map(|x| (x.0, x.1, self.go(x.2))).collect();
                    for (x, y) in xs.iter().zip(&mut ys) { if let (Mode::Explicit, AN::Proj(_, l)) = (x.0, self.tr.l.o.n(x.2)) { let rules = self.rules(l, true); if let Some(r) = self.rule(rules, x.2, &[], 2) { y.2 = r } } }
                    if let AN::Global(g, l) = hn {
                        let ls: Vec<String> = self.text(l).split(", ").map(String::from).collect();
                        for (p, v, u, c) in crate::pretty::categories(self.text(g)) { if p < ys.len() && v.max(u) < ls.len() { ys[p].2 = self.category(&ls[v], &ls[u], ys[c].2, xs[p].2) } }
                    }
                    let r = put(self.o(), f, &ys);
                    if let AN::Global(g, _) = hn { let g = self.text(g).to_string(); if let Some(x) = self.literal(&g, &ys) { self.o().alts.insert(r, x); } }
                    r
                });
                let mut r = self.join(r).or_else(|| self.natural(r)).unwrap_or(r);
                if let (true, Some(&(Mode::Explicit, _, x))) = (rules.iter().any(|r| r.checked == 3), xs.last()) {
                    let y = self.go(x);
                    let alt = self.tr.l.o.alts.get(&y).copied();
                    let ys = [&xs[..xs.len() - 1], &[(Mode::Explicit, 0, alt.unwrap_or(y))]].concat();
                    if let Some(z) = self.rule(rules, h, &ys, 3) { if alt.is_some() { self.o().alts.insert(r, z); } else { r = z } }
                }
                if let Some(x) = self.rule(rules, h, &xs, 4).filter(|&x| x != r) { self.o().shown.insert(r, x); }
                if let (AN::Global(..), Some(x)) = (hn, self.rule(rules, h, &xs, 2)) { if x != r { self.o().written.insert(r, x); } }
                if let Some(x) = self.rule(rules, h, &xs, 1).filter(|&x| x != r && !matches!(self.tr.l.o.n(r), AN::Ann(..))) { self.o().alts.insert(r, x); }
                if let AN::Global(g, _) = hn { if !self.tr.l.o.alts.contains_key(&r) && (self.text(g) == self.rs.funlike[3] || self.mk.contains_key(self.text(g))) {
                    let (g, ys) = (self.text(g).to_string(), xs.iter().map(|x| (x.0, x.1, self.go(x.2))).collect::<Vec<_>>());
                    if let Some(x) = self.literal(&g, &ys) { self.o().alts.insert(r, x); }
                } }
                self.done.insert(a, r);
                return r;
            }
            AN::Lam(v, x) => {
                let mut b = x;
                while let AN::Lam(_, c) = self.tr.l.o.n(b) { b = c }
                if let AN::Global(g, _) = self.tr.l.o.n(spine(&self.tr.l.o, b).0) {
                    if let Some(rules) = self.rs.lams.get(self.text(g)) { if let Some(r) = self.rule(rules, a, &[], 0) { self.done.insert(a, r); return r } }
                }
                AN::Lam(v, self.go(x))
            }
            AN::TLam(v, t, x) => { let t = self.go(t); AN::TLam(v, t, self.go(x)) }
            AN::Pi(k, v, t, x) => { let t = self.go(t); AN::Pi(k, v, t, self.go(x)) }
            AN::Sigma(v, t, x) => { let t = self.go(t); AN::Sigma(v, t, self.go(x)) }
            AN::Let(v, t, e, x) => { let (t, e) = (self.go(t), self.go(e)); AN::Let(v, t, e, self.go(x)) }
            AN::Ann(t, x) => { let t = self.go(t); AN::Ann(t, self.go(x)) }
            AN::Record(l, xs) => AN::Record(l, self.list(xs)),
            AN::Tuple(xs) => AN::Tuple(self.list(xs)),
            AN::Coe(v, xs) => AN::Coe(v, self.list(xs)),
            AN::Unfold(k, x) => AN::Unfold(k, self.go(x)),
            AN::Mark(k, x) => AN::Mark(k, self.go(x)),
            AN::Elim(x, ms, cs) => { let x = self.go(x); let ms = self.list(ms); AN::Elim(x, ms, self.list(cs)) }
            AN::Case(c, s, x) => AN::Case(c, s, self.go(x)),
            AN::Raw(s, xs) => {
                // $g is a bare name; what an unfold names unfolds below it
                let t = self.text(s);
                let (bare, unfold): (Vec<bool>, bool) = (t.match_indices('$').map(|(i, _)| t[i + 1..].starts_with('g')).collect(), t.starts_with("cunfold "));
                let (xs, mark) = (self.tr.l.o.lists[xs as usize].clone(), self.line.len());
                if unfold { for (&x, _) in xs.iter().zip(&bare).filter(|x| *x.1) { if let AN::Global(g, _) = self.tr.l.o.n(x) { let g = self.text(g).to_string(); self.line.push(g) } } }
                let was = unfold.then(|| std::mem::take(&mut self.done));
                let ys: Vec<A> = xs.into_iter().zip(bare).map(|(x, b)| if b { x } else { self.go(x) }).collect();
                if let Some(d) = was { self.done = d; self.line.truncate(mark) }
                AN::Raw(s, self.o().list(&ys))
            }
            n => n,
        };
        let r = self.o().mk(n);
        self.done.insert(a, r);
        r
    }
}
/// The slot in notation. It comes after inst::slot.
pub fn slot(tr: &mut Tr, s: &Slot) -> Slot {
    let Some(rs) = RULES.get() else { return s.clone() };
    let c = level::item_mask(tr.l.item).0;
    let pos = env().block(c).iter().map(|&x| rs.pos[x as usize]).min().unwrap();
    let mk: Map<String, ItemId> = tr.l.used.iter().filter(|u| u.1 == "main" && matches!(decl(level::item_mask(u.0).0).kind, Kind::Ctor { ind, .. } if matches!(&decl(ind).kind, Kind::Ind(i) if i.structure_like() && i.fields.is_some())))
        .map(|u| (crate::base::item_name(u.0, "main"), u.0)).collect();
    let coded: Set<V> = s.binders.iter().filter_map(|b| { let AN::App(g, x) = tr.l.o.n(b.ty) else { return None }; let (AN::Global(g, _), AN::Var(v)) = (tr.l.o.n(g), tr.l.o.n(x)) else { return None }; (b.mode == Mode::Inst && tr.l.o.text(g) == "Coded").then_some(v) }).collect();
    attempt(|| {
        let mut n = Note { tr, rs, pos, me: s.name.clone(), done: Map::default(), by: Map::default(), mk, free: Map::default(), numeric: Map::default(), line: vec![], coded, locals: Map::default(), implicit: s.binders.iter().filter(|b| b.mode == Mode::Implicit).map(|b| b.var).collect() };
        let mut r = s.clone();
        for b in &mut r.binders { b.ty = n.go(b.ty) }
        r.result = n.go(r.result);
        match &mut r.body {
            Body::Term(t) => {
                if !s.unfolding.is_empty() { n.line = s.unfolding.clone(); n.done.clear() }
                let (h, xs) = spine(n.o(), *t);
                let plain = row(c).is_some() && matches!(n.tr.l.o.n(h), AN::Global(g, _) if crate::names::names().constant(n.text(g)).is_some_and(|k| crate::base::all(k).is_empty() && decl(k).proj.is_none_or(|_| crate::inst::has_slot(k))));
                *t = if plain { let ys: Vec<_> = xs.iter().map(|x| (x.0, x.1, n.go(x.2))).collect(); put(n.o(), h, &ys) } else { n.go(*t) }
            }
            Body::Record(fs) => for f in fs { f.2 = n.go(f.2) },
            Body::Data { ctors, .. } => for c in ctors { c.1 = n.go(c.1) },
            _ => {}
        }
        r
    }).unwrap_or_else(|f| { eprintln!("note {}: {} {}", s.name, f.kind, f.msg); s.clone() })
}
/// It ends in a ≡ a.
fn trivial(o: &Out, mut a: A) -> bool {
    while let AN::Pi(.., b) | AN::Let(.., b) = o.n(a) { a = b }
    let (h, xs) = spine(o, a);
    matches!(o.n(h), AN::Global(g, _) if matches!(o.text(g), "Path" | "◌≡◌" | "◌↔◌" | "◌≐◌")) && matches!(xs[..], [.., x, y] if x.2 == y.2)
}
/// The slot with calls and notation.
pub fn readable(tr: &mut Tr, s: &Slot) -> Slot {
    let mut r = crate::inst::slot(tr, s);
    crate::dec_elim::shorten(tr, &mut r);
    crate::rec::tidy(tr, &mut r);
    let whole = r.result;
    crate::pretty::reduce(&mut tr.l.o, &mut r);
    // A statement that says what a step computes to must not lose the step.
    let written = s.kind == "thm" && !s.lean.is_empty() && decl(level::item_mask(tr.l.item).0).range.is_some();
    if written && trivial(&tr.l.o, r.result) && !trivial(&tr.l.o, whole) { r.result = whole }
    let plain = r;
    let mut r = slot(tr, &plain);
    if written && trivial(&tr.l.o, r.result) && !trivial(&tr.l.o, plain.result) { r.result = plain.result }
    // A notation must not drop the last place that tells an implicit binder.
    let named = |o: &Out, s: &Slot| o.variables(&s.binders.iter().map(|b| b.ty).chain([s.result]).collect::<Vec<_>>());
    if s.binders.iter().any(|b| b.mode == Mode::Implicit) {
        let (before, after) = (named(&tr.l.o, &plain), named(&tr.l.o, &r));
        let lost: Vec<V> = s.binders.iter().filter(|b| b.mode == Mode::Implicit && before.contains(&b.var) && !after.contains(&b.var)).map(|b| b.var).collect();
        for (b, p) in r.binders.iter_mut().zip(&plain.binders) { if !lost.is_empty() && b.mode == Mode::Explicit && { let f = tr.l.o.variables(&[p.ty]); lost.iter().any(|v| f.contains(v)) } { b.ty = p.ty } }
        if !lost.is_empty() { let after = named(&tr.l.o, &r); if lost.iter().any(|v| !after.contains(v)) { r.result = plain.result } }
    }
    r
}
