// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pointers to C functions. No path leads here, so only the compiler makes one.

use crate::marker::PhantomData;

/// `extern "C" fn(A) -> R` means `ExternFn<fn(A) -> R>`. It holds the address of code, and owns no bytes.
#[lang = "extern_fn"]
pub struct ExternFn<F>(&'static (), PhantomData<F>);

impl<F> Copy for ExternFn<F> {}

/// The link puts the function's address in place of the constant's. The compiler builds this same
/// value in a static without calling this.
#[lang = "extern_fn_new"]
pub const fn new<F: 'static>(constant: &'static ((), F), signature: PhantomData<F>) -> ExternFn<F> {
    ExternFn(&constant.0, signature)
}
