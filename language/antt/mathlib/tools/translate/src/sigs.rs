// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The check of the base (`run.sh base`, which sets TR_SIGS). For each constant of base/NAMES.tsv it writes declarations that antt accepts
//! only if the hand-written constant has the type that Lean's type translates to, and, for a definition, converts with Lean's body.
use super::*;

/// The base defines these by other terms than Lean does, so the bodies aren't compared.
/// For those on Nat, base/TrOv.lean gives Lean's equations other proofs, which check against the base's definitions.
const OTHER_BODY: [&str; 11] = ["Nat.add", "Nat.mul", "Nat.pow", "Nat.sub", "Nat.beq", "Nat.ble", "Nat.shiftLeft", "Nat.shiftRight", "Nat.div", "Nat.modCore", "Quot.rec"];

pub fn on() -> bool { static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("TR_SIGS").is_some()); *ON }
/// The items of the base that the dump has.
pub fn roots() -> Vec<ItemId> {
    let mask = |p: &[bool]| p.iter().enumerate().fold(0, |z, (k, &x)| z | (x as level::Mask) << k);
    let all = (0..env().decls.len() as Name).filter(|&c| env().decls[c as usize].is_some());
    all.flat_map(|c| base::rows(c).into_iter().map(move |r| level::item(c, mask(&r.pattern)))).collect()
}

impl Tr {
    /// The declarations that check one item: its type, its code, the record of a predicate, and its body, as far as it has these.
    pub(super) fn held(&mut self, item: ItemId, done: &mut Done) {
        let (c, ls) = self.own(item);
        let sig = self.sig(item);
        let t = self.cx.const_type(c, ls);
        let (xs, r) = self.open_sig(t, &sig);
        let m = self.cx.mark();
        let levels = level::level_params(item);
        // A part of the item applied to variables, and explicit binders for them.
        let at = |t: &mut Tr, part: &'static str, takes: &[bool]| {
            let (mut f, mut bs) = (t.own_global(item, part), vec![]);
            for (i, p) in sig.params.iter().enumerate() {
                let (mut own, mut code) = ((p.mode, &p.name), (p.code_mode, &p.code));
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
        let mut put = |what: &str, binders: Vec<Binder>, result: A, body: A| done.slots.push(Slot { name: format!("held-{what}-{item}"), lean: show(c).into(), kind: "def",
            levels: levels.clone(), binders, result, body: Body::Term(body), abbrev: false, unfolding: vec![], mutual: 0 });
        let (main, bs) = at(self, "main", &sig.takes);
        let result = self.result(r, sig.res);
        put("type", bs.clone(), result, main);
        if sig.res == Res::Former {
            let Sort(l) = self.cx.n(r) else { unreachable!() };
            let l = level::alevel(&self.cx, l);
            let (code, bs) = at(self, "coded", &sig.coded_takes);
            let result = self.l.o.call("Coded", &l, &[main]);
            put("code", bs, result, code);
        }
        if sig.form {
            let (form, mut bs) = at(self, "form", &sig.takes);
            let var = self.l.o.new_var("it", xs.len() as u32 * 2 + 2);
            bs.push(Binder { mode: Mode::Explicit, name: "it".into(), var, ty: form });
            let (it, result) = (self.l.o.var(var), self.l.o.call("El", "", &[main]));
            let out = self.l.o.proj(it, "out");
            put("form", bs, result, out);
        }
        if matches!(decl(c).kind, Kind::Def(..)) && !matches!(sig.res, Res::Proof(_)) && !OTHER_BODY.contains(&show(c).trim_end_matches(".nat")) {
            let (l, b) = (self.alev(r), self.body(c, ls, &xs, r, sig.res).0);
            let same = self.l.o.call("Path", &l, &[result, main, b]);
            let i = self.l.o.blank();
            let proof = self.l.o.lam(i, main);
            put("body", bs, same, proof);
        }
        let t = self.cx.take(m);
        done.sig_needs = self.items_of(t);
    }
}
