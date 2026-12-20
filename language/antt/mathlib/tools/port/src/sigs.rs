// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Holds each row of base/NAMES.tsv (TR_SIGS) or each item of the library (TR_HELD) to the signature that Lean's type translates to,
//! and a definition to Lean's body.
use super::*;

/// These compute by other rules than Lean's bodies, so the bodies aren't compared. base/TrOv.lean proves the equations of those on Nat.
const OTHER: [&str; 11] = ["Nat.add", "Nat.mul", "Nat.pow", "Nat.sub", "Nat.beq", "Nat.ble", "Nat.shiftLeft", "Nat.shiftRight", "Nat.div", "Nat.modCore", "Quot.rec"];

static HELD: std::sync::Mutex<std::collections::BTreeMap<ItemId, String>> = std::sync::Mutex::new(std::collections::BTreeMap::new());
/// For each item that was held: Lean's name, the pattern, and what of it.
pub fn table() -> String { HELD.lock().unwrap().values().cloned().collect() }
pub fn on() -> bool { static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("TR_SIGS").is_some()); *ON }
pub fn roots() -> Vec<ItemId> {
    let mask = |p: &[bool]| p.iter().enumerate().fold(0, |z, (k, &x)| z | (x as level::Mask) << k);
    let all = (0..env().decls.len() as Name).filter(|&c| env().decls[c as usize].is_some());
    all.flat_map(|c| base::rows(c).into_iter().map(move |r| level::item(c, mask(&r.pattern)))).collect()
}

impl Tr {
    pub(super) fn held(&mut self, item: ItemId, done: &mut Done) {
        let (c, ls) = self.own(item);
        let sig = self.sig(item);
        let row = base::is_base(item);
        let first = if sig.res == Res::Pred { "code" } else { "main" };
        let stem = if row { item.to_string() } else { base::item_name(item, first) };
        // what the library has left out of a type is written again over the rest, and must check
        if !row && !crate::table::present(&stem) && crate::table::keeps(item) { HELD.lock().unwrap().insert(item, format!("{}\t{}\twritten again over the library's type\n", show(c), base::pattern_text(&level::item_const(item).1))); }
        if !row && (!crate::table::present(&stem) || crate::note::row(c).is_some() || self.is_ruleset(item)) { return }
        let ours = show(c).starts_with("TrBase.") || show(c).starts_with("Arith.");
        let t = self.cx.const_type(c, ls);
        let (xs, r) = self.open_sig(t, &sig);
        let alias = sig.res == Res::Pred && { let p = self.cx.mk(Const(c, ls)); let p = self.cx.apps(p, &xs); self.unalias(p) != p };
        let m = self.cx.mark();
        let levels = level::level_params(item);
        let at = |t: &mut Tr, part: &'static str, takes: &[bool]| {
            let (mut f, mut bs) = (t.own_global(item, part), vec![]);
            for (i, p) in sig.params.iter().enumerate() {
                let (mut own, mut code) = ((if row { p.mode } else { sig.mode(p, part == "coded") }, &p.name), (p.code_mode, &p.code));
                if let ("coded", Some(k)) = (part, &p.coded) { own = (k.0, &k.1); if let Some(k) = &k.2 { code = (k.0, &k.1) } }
                for (is_code, (mode, name)) in [(false, own), (true, code)] {
                    if is_code && !takes[i] { continue }
                    let (var, ty) = (t.v(xs[i], is_code), t.local_ty(xs[i], is_code));
                    let x = t.l.o.var(var);
                    f = t.l.o.named(f, mode, name, x);
                    bs.push(Binder { mode: Mode::Explicit, name: name.clone(), var, ty });
                }
            }
            (f, bs)
        };
        let mut put = |what: &str, binders: Vec<Binder>, result: A, body: A| done.slots.push(Slot { name: format!("held-{what}-{stem}"), lean: show(c).into(), kind: "def",
            levels: levels.clone(), binders, result, body: Body::Term(body), abbrev: false, instance: false, unfolding: vec![], mutual: 0 });
        let mut line = vec![];
        let (main, bs) = at(self, first, &sig.takes);
        let result = self.result(r, sig.res);
        put("type", bs.clone(), result, main);
        if !ours && sig.res == Res::Former && (row || crate::table::present(&base::item_name(item, "coded"))) {
            let Sort(l) = self.cx.n(r) else { unreachable!() };
            let l = level::alevel(&mut self.cx, l);
            let (code, bs) = at(self, "coded", &sig.coded_takes);
            let result = self.l.o.call("Coded", &l, &[main]);
            put("code", bs, result, code);
        }
        if !ours && sig.form && (row || matches!(decl(c).kind, Kind::Def(..)) && !decl(c).class && !alias && crate::table::present(&base::item_name(item, "form"))) {
            let (form, mut bs) = at(self, "form", &sig.takes);
            let var = self.l.o.new_var("it", xs.len() as u32 * 2 + 2);
            bs.push(Binder { mode: Mode::Explicit, name: "it".into(), var, ty: form });
            let (it, result) = (self.l.o.var(var), self.l.o.call("El", "", &[main]));
            let out = self.l.o.proj(it, "out");
            put("form", bs, result, out);
        }
        let def = matches!(decl(c).kind, Kind::Def(..)) && !matches!(sig.res, Res::Proof(_));
        let alone = if ours { "the translator's own" } else if OTHER.contains(&show(c).trim_end_matches(".nat")) { "other rules" } else if decl(c).proj.is_some() { "projection" } else if base::twin(item).is_some() { "antt's type" } else if crate::kernel::boxed(c).is_some() { "box" } else { "" };
        let tell = |what: &str| { HELD.lock().unwrap().insert(item, format!("{}\t{}\t{}{what}\n", show(c), base::pattern_text(&level::item_const(item).1), if row { "base " } else { "" })); };
        tell(&if def { format!("type alone: {alone}") } else { match decl(c).kind { Kind::Ind(_) => "inductive type", Kind::Ctor { .. } | Kind::Rec(_) => "constructor or recursor", Kind::Def(..) | Kind::Thm(_) => "statement", _ => "type alone: opaque or axiom" }.into() });
        // a derived decision is held by its type, which has one element
        if def && !row { let v = self.value_at(c, ls, &xs); if crate::derive::body(self, c, &xs, v, r, &bs).is_some() { return tell("type alone: derived decision") } }
        if def && alone.is_empty() && crate::clauses::done(item) {
            let Some(s) = done.slots.iter().find(|s| s.name == stem).cloned() else { return };
            let Ok((result, body)) = attempt(|| crate::clauses::held(self, item, &sig, &xs)) else { return tell("type alone: clauses with patterns of antt's types") };
            let unfolding = [s.unfolding.clone(), self.line(&[item])].concat();
            done.slots.push(Slot { name: format!("held-body-{stem}"), kind: "thm", result, body: Body::Term(body), abbrev: false, instance: false, unfolding, ..s });
            return tell("type and clauses");
        }
        if def && alone.is_empty() {
            // a body is compared where it unfolds, so a definition that is shut has the equation under its line
            tell("type and body");
            if !row { return self.held_body(item, &sig, &xs, r, main, result, bs, &stem, done) }
            let (l, b) = (self.alev(r), self.body(c, ls, &xs, r, sig.res).0);
            let same = self.l.o.call("Path", &l, &[result, main, b]);
            let proof = if env().laws.contains_key(&c) || env().clean.contains_key(&c) {
                // along its law
                let (f, v, u, k) = (self.cx.mk(Const(c, ls)), self.value_at(c, ls, &xs), self.cx.sort_of(r), self.cx.mark());
                let e = self.cx.apps(f, &xs);
                let (h, p, path) = (self.cx.call("Eq.refl", &[u], &[r, e]), self.cx.call("Eq", &[u], &[r, e, v]), self.sh(Shape::Path));
                self.l.in_proof = true;
                let proof = self.check(h, p, path);
                self.l.in_proof = false;
                let t = self.cx.take(k);
                let needs = self.items_of(t);
                line = self.line(&needs);
                proof
            } else { line = self.line(&[item]); let i = self.l.o.blank(); self.l.o.lam(i, main) };
            put("body", bs, same, proof);
        }
        if let Some(s) = done.slots.last_mut() { s.unfolding = line }
        let t = self.cx.take(m);
        done.sig_needs = self.items_of(t);
    }
    fn is_ruleset(&mut self, item: ItemId) -> bool { crate::dec_arith::ruleset(self, item).is_some() }
    fn held_body(&mut self, item: ItemId, sig: &Sig, xs: &[E], r: E, main: A, result: A, binders: Vec<Binder>, stem: &str, done: &mut Done) {
        let (c, ls) = self.own(item);
        let m = self.cx.mark();
        self.l.in_proof = true;
        let v = self.value_at(c, ls, xs);
        let b = if sig.res == Res::Former { self.ty(v) } else { self.data_arg(v, r) };
        self.l.in_proof = false;
        let t = self.cx.take(m);
        let mut needs = self.items_of(t);
        needs.push(item);
        let (l, i) = (self.alev(r), self.l.o.blank());
        let l = if sig.res == Res::Former { let Sort(u) = self.cx.n(r) else { unreachable!() }; let u = self.cx.lsucc(u); level::alevel(&mut self.cx, u) } else { l };
        let (same, refl) = (self.l.o.call("Path", &l, &[result, main, b]), self.l.o.lam(i, main));
        let (body, unit) = (self.l.o.mk(AN::Ann(same, refl)), self.l.o.call("Unit", "0", &[]));
        let (x, tt) = (self.l.o.new_var("same", 0), self.l.o.call("tt", "0", &[]));
        let body = self.l.o.mk(AN::Let(x, same, body, tt));
        // proofs in Lean's body may want codes that the definition doesn't take
        let mut binders = binders;
        for (k, wanted) in self.codes_in(xs, &[body]).into_iter().enumerate() {
            let (var, code) = (self.v(xs[k], false), if wanted { self.v(xs[k], true) } else { continue });
            if binders.iter().any(|b| b.var == code) { continue }
            let at = binders.iter().position(|b| b.var == var).unwrap() + 1;
            binders.insert(at, Binder { mode: Mode::Explicit, name: sig.params[k].code.clone(), var: code, ty: self.local_ty(xs[k], true) });
        }
        let unfolding = self.line(&needs);
        done.slots.push(Slot { name: format!("held-body-{stem}"), lean: show(c).into(), kind: "thm", levels: level::level_params(item), binders, result: unit, body: Body::Term(body), abbrev: false, instance: false, unfolding, mutual: 0 });
    }
}
