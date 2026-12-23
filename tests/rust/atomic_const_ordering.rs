// Calls of the const-generic atomic intrinsics against their (trusted) specs in std/lib.rsspec.
// The ordering argument is a fieldless enum value (AtomicOrdering); VOLATILE may be the caller's
// own const generic parameter.

#![no_std]
#![allow(internal_features)]
#![feature(core_intrinsics)]

use core::intrinsics::{self, AtomicOrdering as AO};
//@ use std::intrinsics;

// The place is an atomic_access (std/lib.rsspec); memory in atomic use is the case io == false.
unsafe fn store_release<T: Copy, const VOLATILE: bool>(dst: *mut T, val: T)
//@ req [?f]intrinsics::atomic_points_to(dst, 1, ?inv_) &*& inv_(val) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, 1, inv_);
{
    //@ close [f]intrinsics::atomic_access::<T>(dst, false, inv_);
    unsafe { intrinsics::atomic_store::<T, { AO::Release }, VOLATILE>(dst, val) }
    //@ open [f]intrinsics::atomic_access::<T>(dst, false, inv_);
}

unsafe fn load_seqcst(src: *const u32) -> u32
//@ req [?f]intrinsics::atomic_points_to(src, 1, ?inv_);
//@ ens [f]intrinsics::atomic_points_to(src, 1, inv_) &*& inv_(result) == true;
{
    //@ close [f]intrinsics::atomic_access::<u32>(src, false, inv_);
    let r = unsafe { intrinsics::atomic_load::<u32, { AO::SeqCst }, false>(src) };
    //@ open [f]intrinsics::atomic_access::<u32>(src, false, inv_);
    r
}

// A store with a backing fraction below 1 (a read-only share) must be rejected: it makes no atomic_access.
unsafe fn store_readonly_share(dst: *mut u32, val: u32)
//@ req [?f]intrinsics::atomic_points_to(dst, ?frac, ?inv_) &*& inv_(val) == true &*& frac < 1;
//@ ens [f]intrinsics::atomic_points_to(dst, frac, inv_);
{
    //@ close [f]intrinsics::atomic_access::<u32>(dst, false, inv_); //~should_fail
    unsafe { intrinsics::atomic_store::<u32, { AO::Relaxed }, false>(dst, val) }
}

// Nor without it.
unsafe fn store_readonly_share_direct(dst: *mut u32, val: u32)
//@ req [?f]intrinsics::atomic_points_to(dst, ?frac, ?inv_) &*& inv_(val) == true;
//@ ens [f]intrinsics::atomic_points_to(dst, frac, inv_);
{
    unsafe { intrinsics::atomic_store::<u32, { AO::Relaxed }, false>(dst, val) } //~should_fail
}

// Acquire is not a store ordering: the ordering must reach the spec as its own value (2).
unsafe fn store_acquire(dst: *mut u32, val: u32)
//@ req [?f]intrinsics::atomic_access::<u32>(dst, ?io, ?inv_) &*& inv_(val) == true &*& !io;
//@ ens [f]intrinsics::atomic_access::<u32>(dst, io, inv_);
{
    unsafe { intrinsics::atomic_store::<u32, { AO::Acquire }, false>(dst, val) } //~should_fail
}

// Release is not a load ordering.
unsafe fn load_release(src: *const u32) -> u32
//@ req [?f]intrinsics::atomic_access::<u32>(src, ?io, ?inv_) &*& !io;
//@ ens [f]intrinsics::atomic_access::<u32>(src, io, inv_);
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

// SOUNDNESS (G325). x may be in read-only memory, and then a SeqCst load is undefined behavior.
/*@

fix any_u8(v: u8) -> bool { true }

pred_ctor Pre(p: *u8, f: real)() = [f](*p |-> ?_);
pred_ctor Post(p: *u8, f: real)() = intrinsics::atomic_points_to::<u8>(p, f, any_u8);

@*/

pub fn load_shared<'a>(x: &'a u8) -> u8 {
    let p = x as *const u8;
    //@ assert [?q]lifetime_token('a);
    //@ let f = open_frac_borrow('a, u8_full_borrow_content(_t, x), q);
    //@ open [f]u8_full_borrow_content(_t, x)();
    /*@
    {
        produce_lem_ptr_chunk atomic_block(Pre(x, f), Post(x, f))() {
            open Pre(x, f)();
            div_rem_nonneg(x as *u8 as usize, 1);
            intrinsics::close_atomic_points_to_m::<u8>(x, any_u8);
            close Post(x, f)();
        } {
            close Pre(x, f)();
            perform_atomically();
            open Post(x, f)();
        }
    }
    @*/
    //@ close [1]intrinsics::atomic_access::<u8>(x, false, any_u8); //~should_fail
    let r = unsafe { intrinsics::atomic_load::<u8, { AO::SeqCst }, false>(p) };
    //@ intrinsics::open_atomic_points_to(x);
    //@ close [f]u8_full_borrow_content(_t, x)();
    //@ close_frac_borrow(f, u8_full_borrow_content(_t, x));
    r
}

fn main() {}
