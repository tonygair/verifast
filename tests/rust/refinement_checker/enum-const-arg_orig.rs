// An enum-valued const generic argument (`{ AO::Release }`).

#![allow(internal_features)]
#![feature(core_intrinsics)]

use std::intrinsics::{self, AtomicOrdering as AO};

pub unsafe fn store(dst: *mut u32, val: u32) {
    unsafe { intrinsics::atomic_store::<u32, { AO::Release }, false>(dst, val) }
}

fn main() {}
