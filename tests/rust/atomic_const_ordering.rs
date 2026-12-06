// Calls of the const-generic atomic intrinsics against their (trusted) specs in std/lib.rsspec.
// The ordering argument is a fieldless enum value (AtomicOrdering); VOLATILE may be the caller's
// own const generic parameter.

#![no_std]
#![allow(internal_features)]
#![feature(core_intrinsics)]

use core::intrinsics::{self, AtomicOrdering as AO};
//@ use std::intrinsics;

unsafe fn store_release<T: Copy, const VOLATILE: bool>(dst: *mut T, val: T)
//@ req [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(val) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_);
{
    unsafe { intrinsics::atomic_store::<T, { AO::Release }, VOLATILE>(dst, val) }
}

unsafe fn load_seqcst(src: *const u32) -> u32
//@ req [?f]intrinsics::atomic_points_to(src, ?frac, ?inv_);
//@ ens [f]intrinsics::atomic_points_to(src, frac, inv_) &*& inv_(result) == true;
{
    unsafe { intrinsics::atomic_load::<u32, { AO::SeqCst }, false>(src) }
}

// A store with a backing fraction below 1 (a read-only share) must be rejected.
unsafe fn store_readonly_share(dst: *mut u32, val: u32)
//@ req [?f]intrinsics::atomic_points_to(dst, ?frac, ?inv_) &*& inv_(val) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, frac, inv_);
{
    unsafe { intrinsics::atomic_store::<u32, { AO::Relaxed }, false>(dst, val) } //~should_fail
}

// Acquire is not a store ordering: the ordering must reach the spec as its own value (2).
unsafe fn store_acquire(dst: *mut u32, val: u32)
//@ req [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(val) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_);
{
    unsafe { intrinsics::atomic_store::<u32, { AO::Acquire }, false>(dst, val) } //~should_fail
}

// Release is not a load ordering.
unsafe fn load_release(src: *const u32) -> u32
//@ req [?f]intrinsics::atomic_points_to(src, ?frac, ?inv_);
//@ ens [f]intrinsics::atomic_points_to(src, frac, inv_);
{
    unsafe { intrinsics::atomic_load::<u32, { AO::Release }, false>(src) } //~should_fail
}

// A load with no permission at the address must be rejected.
unsafe fn load_no_permission(src: *const u32) -> u32
//@ req true;
//@ ens true;
{
    unsafe { intrinsics::atomic_load::<u32, { AO::Relaxed }, false>(src) } //~should_fail
}

fn main() {}
