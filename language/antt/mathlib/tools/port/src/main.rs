// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Translates Lean's compiled terms to AnTT.
//!   tr seal DUMP OUT BASE       finds casts (seal.rs)
//!   tr run DUMP OUT BASE …      writes drafts (run.rs)
//!   tr marks DUMP, tr update DUMP MARKS   what a newer Mathlib changes (update.rs)
//! The environment:
//!   inputs   TR_SEAL (the files of 'tr seal'; seal and run need it); TR_OV, TR_EXT, TR_REFOLD, TR_MADE (further dumps);
//!            TR_NAMES, TR_CASTS, TR_NOINST, TR_REPAIR (tables); TR_LIB, TR_LIB_NAMES (a library to translate over)
//!   seal     TR_WRAPS, TR_BOXED, TR_NAMED
//!   run      TR_EXACT (no readable text), TR_NOPROOF (holes for proofs), TR_HELD and TR_SIGS (sigs.rs),
//!            TR_OWN_OUT and TR_OPEN_OUT (write a list of definitions that unfold, and stop)
//!   limits   TR_THREADS, TR_SECS, TR_STACK_MB, TR_BIG
//!   tools    TR_LOG=arith,clauses,dec,fail,fold,paths,rule,seal; TR_LIST=carriers|synonyms
mod base; mod big; mod cases; mod clauses; mod closed; mod dec; mod dec_arith; mod dec_cases; mod dec_elim; mod dec_poly; mod dec_rw; mod decast; mod decl; mod derive;
mod env; mod fold; mod ind; mod inst; mod items; mod kernel; mod level; mod lines; mod names; mod note; mod out; mod paths; mod pretty; mod print; mod prune;
mod rat; mod rec; mod run; mod seal; mod sig; mod split; mod stated; mod table; mod term; mod tr; mod trim; mod twin; mod update; mod util; mod wf; mod wrap;
fn main() {
    let args: Vec<String> = std::env::args().collect();
    std::panic::set_hook(Box::new(|p| if let Some(f) = p.payload().downcast_ref::<util::Fail>() { if util::logs("fail") { eprintln!("fail {} {} at {:?}", f.kind, f.msg, p.location()) } } else { eprintln!("{p}"); if util::logs("fail") { eprintln!("{}", std::backtrace::Backtrace::force_capture()) } }));
    let (least, main): (usize, fn(&[String])) = match args.get(1).map_or("", |s| s) { "run" => (5, run::main), "seal" => (5, seal::main), "marks" => (3, update::marks), "update" => (4, update::main), _ => (usize::MAX, |_| {}) };
    if args.len() < least { eprintln!("usage: tr seal DUMP OUT BASE | run DUMP OUT BASE [OPTION…] | marks DUMP | update DUMP MARKS"); std::process::exit(2) }
    if least == 5 && std::env::var_os("TR_SEAL").is_none() { eprintln!("tr {} needs TR_SEAL; seal.sh shows how it is made", args[1]); std::process::exit(2) }
    let mut e = env::Env::load(&args[2]);
    if args[1] == "run" { note::join(&mut e, &format!("{}/notation", args[4])); inst::join(&mut e, &format!("{}/inst", args[4])) }
    let _ = env::ENV.set(e);
    util::parallel(1, 1, || (), |_, _| main(&args[3..]));
}
