// Modified by Anthropic, 2026-12-14

//! Boxes of uninitialized memory, with no contract yet. A program that reaches this gets no verdict.

use core::mem::MaybeUninit;
use crate::alloc::{allocate_one, allocate_zeroed};
use crate::boxed::Box;

impl<T> Box<T> {
    pub fn new_uninit() -> Box<MaybeUninit<T>> {
        unsafe { Box::from_raw(allocate_one::<MaybeUninit<T>>().as_ptr()) }
    }

    pub fn new_zeroed() -> Box<MaybeUninit<T>> {
        unsafe { Box::from_raw(allocate_zeroed::<MaybeUninit<T>>(1).as_ptr()) }
    }
}

impl<T> Box<MaybeUninit<T>> {
    pub unsafe fn assume_init(self) -> Box<T> {
        unsafe { Box::from_raw(Box::into_raw(self) as *mut T) }
    }

    pub fn write(mut room: Self, value: T) -> Box<T>
    where
        T: Drop,
    {
        (*room).write(value);
        unsafe { room.assume_init() }
    }
}
