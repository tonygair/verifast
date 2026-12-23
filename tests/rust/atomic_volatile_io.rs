// Ch7 (DRAFT, no ruling, 2026-12-23). Volatile atomic loads and stores on I/O memory outside every Rust allocation (io_atomic_slot, atomic_access in
// std/lib.rsspec), and what must be refused.
#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![feature(core_intrinsics)]

use core::intrinsics::{self, AtomicOrdering as AO};
//@ use std::intrinsics;

// A device register: the caller has assumed io_atomic_slot for it (the docs make that the caller's duty).
unsafe fn read_register(reg: *const u32) -> u32
//@ req [_]intrinsics::io_atomic_slot::<u32>(reg, intrinsics::atomic_inv_true) &*& reg as usize % intrinsics::atomic_align_of::<u32>() == 0;
//@ ens true;
{
    //@ close [1/2]intrinsics::atomic_access::<u32>(reg, true, intrinsics::atomic_inv_true);
    let v = unsafe { intrinsics::atomic_load::<u32, { AO::Acquire }, true>(reg) };
    //@ leak [1/2]intrinsics::atomic_access::<u32>(reg, true, _);
    v
}

unsafe fn write_register(reg: *mut u32, v: u32)
//@ req [_]intrinsics::io_atomic_slot::<u32>(reg, intrinsics::atomic_inv_true) &*& reg as usize % intrinsics::atomic_align_of::<u32>() == 0;
//@ ens true;
{
    //@ close [1/2]intrinsics::atomic_access::<u32>(reg, true, intrinsics::atomic_inv_true);
    unsafe { intrinsics::atomic_store::<u32, { AO::Release }, true>(reg, v) };
    //@ leak [1/2]intrinsics::atomic_access::<u32>(reg, true, _);
}

// Generic in VOLATILE, as std's helpers are: I/O memory only if VOLATILE is true.
unsafe fn load_any<const VOLATILE: bool>(src: *const u32) -> u32
//@ req [?f]intrinsics::atomic_access::<u32>(src, ?io, ?inv_) &*& (!io || int_of_const(typeid(VOLATILE)) == 1);
//@ ens [f]intrinsics::atomic_access::<u32>(src, io, inv_) &*& inv_(result) == true;
{
    unsafe { intrinsics::atomic_load::<u32, { AO::SeqCst }, VOLATILE>(src) }
}

// A bool register: the values read must satisfy the slot's invariant, and stores must keep it.
/*@
fix is_bit(v: u8) -> bool { v == 0 || v == 1 }
@*/
unsafe fn bool_register(reg: *mut u8) -> u8
//@ req [_]intrinsics::io_atomic_slot::<u8>(reg, is_bit) &*& reg as usize % intrinsics::atomic_align_of::<u8>() == 0;
//@ ens result == 0 || result == 1;
{
    //@ close [1/2]intrinsics::atomic_access::<u8>(reg, true, is_bit);
    let v = unsafe { intrinsics::atomic_load::<u8, { AO::Relaxed }, true>(reg) };
    unsafe { intrinsics::atomic_store::<u8, { AO::Relaxed }, true>(reg, 1) };
    //@ leak [1/2]intrinsics::atomic_access::<u8>(reg, true, _);
    v
}

// Refused: a store that breaks the invariant.
unsafe fn bool_register_two(reg: *mut u8)
//@ req [_]intrinsics::io_atomic_slot::<u8>(reg, is_bit) &*& reg as usize % intrinsics::atomic_align_of::<u8>() == 0;
//@ ens true;
{
    //@ close [1/2]intrinsics::atomic_access::<u8>(reg, true, is_bit);
    unsafe { intrinsics::atomic_store::<u8, { AO::Relaxed }, true>(reg, 2) }; //~should_fail
}

// Refused: a non-volatile access to I/O memory.
unsafe fn not_volatile(reg: *const u32) -> u32
//@ req [_]intrinsics::io_atomic_slot::<u32>(reg, intrinsics::atomic_inv_true) &*& reg as usize % intrinsics::atomic_align_of::<u32>() == 0;
//@ ens true;
{
    //@ close [1/2]intrinsics::atomic_access::<u32>(reg, true, intrinsics::atomic_inv_true);
    unsafe { intrinsics::atomic_load::<u32, { AO::Relaxed }, false>(reg) } //~should_fail
}

unsafe fn not_volatile_store(reg: *mut u32)
//@ req [_]intrinsics::io_atomic_slot::<u32>(reg, intrinsics::atomic_inv_true) &*& reg as usize % intrinsics::atomic_align_of::<u32>() == 0;
//@ ens true;
{
    //@ close [1/2]intrinsics::atomic_access::<u32>(reg, true, intrinsics::atomic_inv_true);
    unsafe { intrinsics::atomic_store::<u32, { AO::Relaxed }, false>(reg, 0) } //~should_fail
}

// Refused: generic in VOLATILE, with I/O memory, without knowing that VOLATILE is true.
unsafe fn load_any_io<const VOLATILE: bool>(src: *const u32) -> u32
//@ req [_]intrinsics::io_atomic_slot::<u32>(src, intrinsics::atomic_inv_true) &*& src as usize % intrinsics::atomic_align_of::<u32>() == 0;
//@ ens true;
{
    //@ close [1/2]intrinsics::atomic_access::<u32>(src, true, intrinsics::atomic_inv_true);
    unsafe { intrinsics::atomic_load::<u32, { AO::SeqCst }, VOLATILE>(src) } //~should_fail
}

/*@

// Refused: misaligned.
lem misaligned(reg: *u32)
    req [_]intrinsics::io_atomic_slot::<u32>(reg, intrinsics::atomic_inv_true) &*& reg as usize % intrinsics::atomic_align_of::<u32>() != 0;
    ens [1/2]intrinsics::atomic_access::<u32>(reg, true, intrinsics::atomic_inv_true);
{
    close [1/2]intrinsics::atomic_access::<u32>(reg, true, intrinsics::atomic_inv_true); //~should_fail
}

// Refused: I/O memory is no Rust memory. Nothing gives an atomic_points_to for it ..
lem io_is_no_slot(reg: *u32)
    req [_]intrinsics::io_atomic_slot::<u32>(reg, intrinsics::atomic_inv_true) &*& reg as usize % intrinsics::atomic_align_of::<u32>() == 0;
    ens true;
{
    close [1/2]intrinsics::atomic_access::<u32>(reg, true, intrinsics::atomic_inv_true);
    open [1/2]intrinsics::atomic_access::<u32>(reg, true, intrinsics::atomic_inv_true);
    assert [_]intrinsics::atomic_points_to::<u32>(reg, _, _); //~should_fail
}

// .. nor a place for a reference.
lem io_is_no_place(reg: *u32)
    req [_]intrinsics::io_atomic_slot::<u32>(reg, intrinsics::atomic_inv_true) &*& object_pointer_within_limits(reg, 4) == true;
    ens atomic_place(reg);
{
    intrinsics::begin_atomic_place::<u32, u32>(reg, reg); //~should_fail
}

// .. nor a place for a type without bytes (a volatile atomic store of `()`).
lem io_zst(reg: *())
    req [_]intrinsics::io_atomic_slot::<()>(reg, intrinsics::atomic_inv_true) &*& reg as usize % intrinsics::atomic_align_of::<()>() == 0;
    ens [1/2]intrinsics::atomic_access::<()>(reg, true, intrinsics::atomic_inv_true);
{
    close [1/2]intrinsics::atomic_access::<()>(reg, true, intrinsics::atomic_inv_true); //~should_fail
}

// .. nor a slot of another size.
lem io_other_size(reg: *u32)
    req [_]intrinsics::io_atomic_slot::<u32>(reg, intrinsics::atomic_inv_true) &*& reg as usize % intrinsics::atomic_align_of::<u32>() == 0;
    ens [1/2]intrinsics::atomic_access::<u16>(reg as *u16, true, intrinsics::atomic_inv_true);
{
    close [1/2]intrinsics::atomic_access::<u16>(reg as *u16, true, intrinsics::atomic_inv_true); //~should_fail
}

@*/

fn main() {}
