// Must be rejected: the ordering argument differs from the original (SeqCst instead of Release).

#![allow(internal_features)]
#![feature(core_intrinsics)]

use std::intrinsics::{self, AtomicOrdering as AO};

pub unsafe fn store(dst: *mut u32, val: u32) {
    unsafe { intrinsics::atomic_store::<u32, { AO::SeqCst }, false>(dst, val) }
}

fn main() {}
