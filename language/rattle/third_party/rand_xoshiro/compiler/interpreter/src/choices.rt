// Copyright 2018 Developers of the Rand project.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.
// Modified by Anthropic, 2026-12-14

//! The source of every choice that the semantics leaves open.

/// A SplitMix64 generator.
#[derive(Drop)]
pub(crate) struct Choices {
    state: u64,
    pub(crate) has_one_nan: bool,
    pub(crate) has_chosen_nan: bool,
}

impl Choices {
    pub(crate) fn new(seed: u64, has_one_nan: bool) -> Self {
        Choices {
            state: seed,
            has_one_nan,
            has_chosen_nan: false,
        }
    }

    pub(crate) fn bits(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);

        let mut mixed = self.state;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    pub(crate) fn below(&mut self, count: usize) -> usize
        requires { 0 < count }
        ensures { result < count }
    {
        self.bits() as usize % count
    }

    pub(crate) fn one_in(&mut self, count: usize) -> bool
        requires { 0 < count }
    {
        self.below(count) == 0
    }
}
