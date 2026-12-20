// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparisons by a method's name, for what has no size. The traits are for `&Path`, and so take a `&&Path`.

use core::cmp::Ordering;
use crate::ffi::{RefCStr, RefOsStr};
use crate::path::RefPath;

macro_rules! compared_by_name {
    ($($Ref:ident)*) => {$(
        impl $Ref<'_> {
            pub fn eq(self, other: $Ref<'_>) -> bool {
                self == other
            }

            pub fn ne(self, other: $Ref<'_>) -> bool {
                self != other
            }

            pub fn cmp(self, other: $Ref<'_>) -> Ordering {
                Ord::cmp(&self, &other)
            }

            pub fn partial_cmp(self, other: $Ref<'_>) -> Option<Ordering> {
                Some(Ord::cmp(&self, &other))
            }

            pub fn lt(self, other: $Ref<'_>) -> bool {
                self < other
            }

            pub fn le(self, other: $Ref<'_>) -> bool {
                self <= other
            }

            pub fn gt(self, other: $Ref<'_>) -> bool {
                self > other
            }

            pub fn ge(self, other: $Ref<'_>) -> bool {
                self >= other
            }
        }
    )*};
}

compared_by_name!(RefCStr RefOsStr RefPath);
