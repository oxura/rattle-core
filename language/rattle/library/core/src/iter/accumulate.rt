// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sums and products. Those of integers panic on overflow.

use crate::iter::until::{UntilError, UntilNone};
use crate::ops::{Add, Mul};

#[default_in_dyn]
pub trait Sum<A = Self> {
    ghost start_gives: { Option Self → Type 0 } = { λ _. ⊤ };
    ghost step_gives: { Self → A → Bool → (after : Self) → Type 0 } = { λ _ _ _ _. ⊤ };

    fn sum<I: Iterator<Item = A> + Drop>(terms: I) -> Self;

    /// If this gives a value, an iterator's `sum` goes on from it by `sum_one`.
    fn start_sum() -> Option<Self>
        ensures { start_gives result }
    {
        None
    }

    /// Returns whether it wants more.
    #[partial]
    fn sum_one(so_far: &mut Self, term: A) -> bool
        ensures { step_gives so_far.old term result so_far.new }
    {
        abort()
    }
}

#[default_in_dyn]
pub trait Product<A = Self> {
    ghost start_gives: { Option Self → Type 0 } = { λ _. ⊤ };
    ghost step_gives: { Self → A → Bool → (after : Self) → Type 0 } = { λ _ _ _ _. ⊤ };

    fn product<I: Iterator<Item = A> + Drop>(factors: I) -> Self;

    /// If this gives a value, an iterator's `product` goes on from it by `product_one`.
    fn start_product() -> Option<Self>
        ensures { start_gives result }
    {
        None
    }

    /// Returns whether it wants more.
    #[partial]
    fn product_one(so_far: &mut Self, factor: A) -> bool
        ensures { step_gives so_far.old factor result so_far.new }
    {
        abort()
    }
}

#[inline]
#[partial]
pub(crate) fn sum<A, I: Iterator<Item = A> + Drop, S: Sum<A>>(mut terms: I) -> S
    ensures { specs.iter.Collects S-Sum.step_gives I-Iterator.next_gives S-Sum.start_gives terms result }
    total_if {
        specs.ending.RunsOut I-Iterator.remaining (I-Iterator.next-total_if this-call) terms
        × (S-Sum.start_gives None → ⊥)
        × S-Sum.start_sum-total_if this-call
        × ((c : _) (x : _) → S-Sum.sum_one-total_if this-call c x)
        × ((x : _) → I-Drop.drop-total_if this-call x)
    }
    panics_only_if {
        S-Sum.start_gives None
        ⊎ S-Sum.start_sum-allows this-call panic
        ⊎ ((c : _) × (x : _)
          × specs.iter.IsOffered S-Sum.step_gives I-Iterator.next_gives S-Sum.start_gives terms c.old x
          × S-Sum.sum_one-allows this-call c x panic)
        ⊎ ((x : _) × I-Iterator.next-allows this-call x panic)
        ⊎ ((x : _) × I-Drop.drop-allows this-call x panic)
    }
{
    let Some(mut so_far) = S::start_sum() else {
        return sum_whole(terms);
    };
    while let Some(term) = terms.next() {
        if !S::sum_one(&mut so_far, term) {
            break;
        }
    }
    so_far
}

#[inline]
#[partial]
pub(crate) fn product<A, I: Iterator<Item = A> + Drop, P: Product<A>>(mut factors: I) -> P
    ensures { specs.iter.Collects P-Product.step_gives I-Iterator.next_gives P-Product.start_gives factors result }
    total_if {
        specs.ending.RunsOut I-Iterator.remaining (I-Iterator.next-total_if this-call) factors
        × (P-Product.start_gives None → ⊥)
        × P-Product.start_product-total_if this-call
        × ((c : _) (x : _) → P-Product.product_one-total_if this-call c x)
        × ((x : _) → I-Drop.drop-total_if this-call x)
    }
    panics_only_if {
        P-Product.start_gives None
        ⊎ P-Product.start_product-allows this-call panic
        ⊎ ((c : _) × (x : _)
          × specs.iter.IsOffered P-Product.step_gives I-Iterator.next_gives P-Product.start_gives factors c.old x
          × P-Product.product_one-allows this-call c x panic)
        ⊎ ((x : _) × I-Iterator.next-allows this-call x panic)
        ⊎ ((x : _) × I-Drop.drop-allows this-call x panic)
    }
{
    let Some(mut so_far) = P::start_product() else {
        return product_whole(factors);
    };
    while let Some(factor) = factors.next() {
        if !P::product_one(&mut so_far, factor) {
            break;
        }
    }
    so_far
}

#[inline]
#[partial]
fn sum_whole<A, I: Iterator<Item = A> + Drop, S: Sum<A>>(terms: I) -> S {
    S::sum(terms)
}

#[inline]
#[partial]
fn product_whole<A, I: Iterator<Item = A> + Drop, P: Product<A>>(factors: I) -> P {
    P::product(factors)
}

/// It stops at the first `None`.
impl<A: Drop, T: Sum<A> + Drop> Sum<Option<A>> for Option<T> {
    ghost start_gives = { specs.iter.StartsAs (λ (it : T). Some it) T-Sum.start_gives };
    ghost step_gives = { specs.iter.AddsSome T-Sum.step_gives };

    #[partial]
    fn sum<I: Iterator<Item = Option<A>> + Drop>(terms: I) -> Option<T> {
        let mut values = UntilNone::new(terms);
        let sum = T::sum(&mut values);
        values.finish(sum)
    }

    fn start_sum() -> Option<Option<T>> {
        match T::start_sum() {
            Some(start) => return Some(Some(start)),
            None => return None,
        }
    }

    #[inline]
    #[partial]
    fn sum_one(so_far: &mut Option<T>, term: Option<A>) -> bool {
        let Some(value) = term else {
            *so_far = None;
            return false;
        };
        match so_far {
            Some(total) => return T::sum_one(total, value),
            None => return false,
        }
    }
}

/// It stops at the first error.
impl<A: Drop, E: Drop, T: Sum<A> + Drop> Sum<Result<A, E>> for Result<T, E> {
    ghost start_gives = { specs.iter.StartsAs (λ (it : T). Ok it) T-Sum.start_gives };
    ghost step_gives = { specs.iter.AddsOk T-Sum.step_gives };

    #[partial]
    fn sum<I: Iterator<Item = Result<A, E>> + Drop>(terms: I) -> Result<T, E> {
        let mut values = UntilError::new(terms);
        let sum = T::sum(&mut values);
        values.finish(sum)
    }

    fn start_sum() -> Option<Result<T, E>> {
        match T::start_sum() {
            Some(start) => return Some(Ok(start)),
            None => return None,
        }
    }

    #[inline]
    #[partial]
    fn sum_one(so_far: &mut Result<T, E>, term: Result<A, E>) -> bool {
        match term {
            Ok(value) => match so_far {
                Ok(total) => return T::sum_one(total, value),
                Err(_) => return false,
            },
            Err(error) => {
                *so_far = Err(error);
                return false;
            }
        }
    }
}

/// It stops at the first `None`.
impl<A: Drop, T: Product<A> + Drop> Product<Option<A>> for Option<T> {
    ghost start_gives = { specs.iter.StartsAs (λ (it : T). Some it) T-Product.start_gives };
    ghost step_gives = { specs.iter.AddsSome T-Product.step_gives };

    #[partial]
    fn product<I: Iterator<Item = Option<A>> + Drop>(factors: I) -> Option<T> {
        let mut values = UntilNone::new(factors);
        let product = T::product(&mut values);
        values.finish(product)
    }

    fn start_product() -> Option<Option<T>> {
        match T::start_product() {
            Some(start) => return Some(Some(start)),
            None => return None,
        }
    }

    #[inline]
    #[partial]
    fn product_one(so_far: &mut Option<T>, factor: Option<A>) -> bool {
        let Some(value) = factor else {
            *so_far = None;
            return false;
        };
        match so_far {
            Some(total) => return T::product_one(total, value),
            None => return false,
        }
    }
}

/// It stops at the first error.
impl<A: Drop, E: Drop, T: Product<A> + Drop> Product<Result<A, E>> for Result<T, E> {
    ghost start_gives = { specs.iter.StartsAs (λ (it : T). Ok it) T-Product.start_gives };
    ghost step_gives = { specs.iter.AddsOk T-Product.step_gives };

    #[partial]
    fn product<I: Iterator<Item = Result<A, E>> + Drop>(factors: I) -> Result<T, E> {
        let mut values = UntilError::new(factors);
        let product = T::product(&mut values);
        values.finish(product)
    }

    fn start_product() -> Option<Result<T, E>> {
        match T::start_product() {
            Some(start) => return Some(Ok(start)),
            None => return None,
        }
    }

    #[inline]
    #[partial]
    fn product_one(so_far: &mut Result<T, E>, factor: Result<A, E>) -> bool {
        match factor {
            Ok(value) => match so_far {
                Ok(total) => return T::product_one(total, value),
                Err(_) => return false,
            },
            Err(error) => {
                *so_far = Err(error);
                return false;
            }
        }
    }
}

macro_rules! integers {
    (
        $Trait:ident $method:ident $start:ident $one:ident $first:literal, $both:path,
        $with:path, $seen:path, $fits:path: $($number:ident $at:path),*
    ) => {$(
        impl $Trait for $number {
            ghost start_gives = { λ it. it ≡ Some ( $seen ) };
            ghost step_gives = { specs.accumulate.Becomes ( $with ) };

            #[partial]
            fn $method<I: Iterator<Item = $number> + Drop>(mut items: I) -> $number {
                let mut so_far: $number = $first;
                while let Some(item) = items.next() {
                    so_far = $both(so_far, item);
                }
                so_far
            }

            #[inline]
            fn $start() -> Option<$number> {
                Some($first)
            }

            #[inline]
            fn $one(so_far: &mut $number, item: $number) -> bool
                panics_only_if { $at usize_bits λ bits. ¬ $fits bits ($with so_far.old item) }
            {
                *so_far = $both(*so_far, item);
                true
            }
        }

        impl<'a> $Trait<&'a $number> for $number {
            ghost start_gives = { λ it. it ≡ Some ( $seen ) };
            ghost step_gives = { specs.accumulate.Becomes (λ total item. ( $with ) total item.now) };

            #[partial]
            fn $method<I: Iterator<Item = &'a $number> + Drop>(mut items: I) -> $number {
                let mut so_far: $number = $first;
                while let Some(&item) = items.next() {
                    so_far = $both(so_far, item);
                }
                so_far
            }

            #[inline]
            fn $start() -> Option<$number> {
                Some($first)
            }

            #[inline]
            fn $one(so_far: &mut $number, item: &'a $number) -> bool
                panics_only_if { $at usize_bits λ bits. ¬ $fits bits ($with so_far.old item.now) }
            {
                *so_far = $both(*so_far, *item);
                true
            }
        }
    )*};
}

integers! {
    Sum sum start_sum sum_one 0, Add::add,
    specs::Traits::Iterator::Accumulate::plus, specs::Traits::Iterator::Accumulate::naught,
    specs::Traits::Iterator::Accumulate::HasBits:
    u8 specs::Numbers::Int::At8, u16 specs::Numbers::Int::At16, u32 specs::Numbers::Int::At32,
    u64 specs::Numbers::Int::At64, u128 specs::Numbers::Int::At128, usize specs::Numbers::Int::AtWord
}

integers! {
    Sum sum start_sum sum_one 0, Add::add,
    specs::Traits::Iterator::Accumulate::plus_signed, specs::Traits::Iterator::Accumulate::naught_signed,
    specs::Numbers::Int::Fits:
    i8 specs::Numbers::Int::At8, i16 specs::Numbers::Int::At16, i32 specs::Numbers::Int::At32,
    i64 specs::Numbers::Int::At64, i128 specs::Numbers::Int::At128, isize specs::Numbers::Int::AtWord
}

integers! {
    Product product start_product product_one 1, Mul::mul,
    specs::Traits::Iterator::Accumulate::times, specs::Traits::Iterator::Accumulate::one,
    specs::Traits::Iterator::Accumulate::HasBits:
    u8 specs::Numbers::Int::At8, u16 specs::Numbers::Int::At16, u32 specs::Numbers::Int::At32,
    u64 specs::Numbers::Int::At64, u128 specs::Numbers::Int::At128, usize specs::Numbers::Int::AtWord
}

integers! {
    Product product start_product product_one 1, Mul::mul,
    specs::Traits::Iterator::Accumulate::times_signed, specs::Traits::Iterator::Accumulate::one_signed,
    specs::Numbers::Int::Fits:
    i8 specs::Numbers::Int::At8, i16 specs::Numbers::Int::At16, i32 specs::Numbers::Int::At32,
    i64 specs::Numbers::Int::At64, i128 specs::Numbers::Int::At128, isize specs::Numbers::Int::AtWord
}

macro_rules! floats {
    ($Trait:ident $method:ident $first:expr, $both:path, $($number:ident)*) => {$(
        impl $Trait for $number {
            #[partial]
            fn $method<I: Iterator<Item = $number> + Drop>(mut items: I) -> $number {
                let mut so_far: $number = $first;
                while let Some(item) = items.next() {
                    so_far = $both(so_far, item);
                }
                so_far
            }
        }

        impl<'a> $Trait<&'a $number> for $number {
            #[partial]
            fn $method<I: Iterator<Item = &'a $number> + Drop>(mut items: I) -> $number {
                let mut so_far: $number = $first;
                while let Some(&item) = items.next() {
                    so_far = $both(so_far, item);
                }
                so_far
            }
        }
    )*};
}

floats!(Sum sum -0.0, Add::add, f32 f64);
floats!(Product product 1.0, Mul::mul, f32 f64);
