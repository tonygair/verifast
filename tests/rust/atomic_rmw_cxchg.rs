// The const-generic exchange, read-modify-write and compare-exchange intrinsics against their
// (trusted) specs in std/lib.rsspec.

#![no_std]
#![allow(internal_features)]
#![feature(core_intrinsics)]

use core::intrinsics::{self, AtomicOrdering as AO};
//@ use std::intrinsics;

unsafe fn swap_acqrel<T: Copy>(dst: *mut T, val: T) -> T
//@ req [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(val) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result) == true;
{
    unsafe { intrinsics::atomic_xchg::<T, { AO::AcqRel }>(dst, val) }
}

unsafe fn add_seqcst(dst: *mut u32, val: u32) -> u32
//@ req [?f]intrinsics::atomic_points_to(dst, 1, intrinsics::atomic_inv_true);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, intrinsics::atomic_inv_true);
{
    unsafe { intrinsics::atomic_xadd::<u32, u32, { AO::SeqCst }>(dst, val) }
}

unsafe fn umax_relaxed(dst: *mut u64, val: u64) -> u64
//@ req [?f]intrinsics::atomic_points_to(dst, 1, intrinsics::atomic_inv_true);
//@ ens [f]intrinsics::atomic_points_to(dst, 1, intrinsics::atomic_inv_true);
{
    unsafe { intrinsics::atomic_umax::<u64, { AO::Relaxed }>(dst, val) }
}

unsafe fn cas_acqrel_acquire<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
{
    unsafe { intrinsics::atomic_cxchg::<T, { AO::AcqRel }, { AO::Acquire }>(dst, old, new) }
}

unsafe fn casweak_release_relaxed<T: Copy>(dst: *mut T, old: T, new: T) -> (T, bool)
//@ req [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_) &*& inv_(result.0) == true;
{
    unsafe { intrinsics::atomic_cxchgweak::<T, { AO::Release }, { AO::Relaxed }>(dst, old, new) }
}

// A swap through a read-only share must be rejected.
unsafe fn swap_readonly_share(dst: *mut u32, val: u32) -> u32
//@ req [?f]intrinsics::atomic_points_to(dst, ?frac, ?inv_) &*& inv_(val) == true;
//@ ens true;
{
    unsafe { intrinsics::atomic_xchg::<u32, { AO::Relaxed }>(dst, val) } //~should_fail
}

// A read-modify-write on a slot with a non-trivial invariant (e.g. a bool's 0/1) must be rejected.
unsafe fn add_on_invariant_slot(dst: *mut u8, val: u8) -> u8
//@ req [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_ != intrinsics::atomic_inv_true;
//@ ens true;
{
    unsafe { intrinsics::atomic_xadd::<u8, u8, { AO::Relaxed }>(dst, val) } //~should_fail
}

// A compare-exchange whose failure ordering is Release must be rejected.
unsafe fn cas_fail_release(dst: *mut u32, old: u32, new: u32) -> (u32, bool)
//@ req [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == true;
//@ ens true;
{
    unsafe { intrinsics::atomic_cxchg::<u32, { AO::SeqCst }, { AO::Release }>(dst, old, new) } //~should_fail
}

// A compare-exchange whose new value breaks the invariant must be rejected.
unsafe fn cas_bad_new(dst: *mut u32, old: u32, new: u32) -> (u32, bool)
//@ req [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(new) == false;
//@ ens true;
{
    unsafe { intrinsics::atomic_cxchg::<u32, { AO::SeqCst }, { AO::SeqCst }>(dst, old, new) } //~should_fail
}

fn main() {}
