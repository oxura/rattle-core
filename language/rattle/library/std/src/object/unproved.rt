// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How an `Arc` or an `Rc` of a `dyn` is upcast, or opened for a method that takes `self` in one. The compiler
//! calls these by their paths, around what it does for a box. That box points to the counts, so nothing else may
//! use or drop it. A program that reaches this gets no verdict.
//!
//! TODO(counted-dyn): this is a stopgap. The logic has to upcast and open these pointers itself, and then
//! this goes.

use core::mem::transmute;
use crate::boxed::Box;
use crate::object::BoxDyn;

macro_rules! as_a_box {
    ($module:ident, $sized:ident, $plain:ident) => {
        pub mod $module {
            use super::*;
            use crate::$module::{$plain, $sized};

            #[inline]
            pub unsafe fn into_box<D>(pointer: $plain<D>) -> BoxDyn<D> {
                unsafe { transmute(pointer) }
            }

            #[inline]
            pub unsafe fn from_box<D>(words: BoxDyn<D>) -> $plain<D> {
                unsafe { transmute(words) }
            }

            #[inline]
            pub unsafe fn from_opened<T>(opened: Box<T>) -> $sized<T> {
                unsafe { transmute(opened) }
            }
        }
    };
}

as_a_box!(rc, Rc, RcDyn);
as_a_box!(sync, Arc, ArcDyn);
