// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A whole program's MIR in one file, which `verified compile` reads.

use base::{IdVec, ItemId};
use codegen::Unit;
use limits::CompilationConfig;
use mir_library::Bodies;
use object::Rope;

/// The limits and `main`, then the crates and their hints for the optimizers.
pub type MirFile = ((CompilationConfig, ItemId), (IdVec<(), Unit>, Rope));

pub fn to_bytes(
    crates: Vec<Unit>,
    hints: &[Bodies],
    main: ItemId,
    limits: CompilationConfig,
) -> Vec<u8> {
    let hints = Rope::from_vec(encoding::list_to_bytes(hints, 0));
    let file: MirFile = ((limits, main), (IdVec::from_vec(crates), hints));
    encoding::to_bytes(&file)
}
