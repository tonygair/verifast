// Ch7 (DRAFT, no ruling, 2026-12-23). A from_ptr in the style of core::sync::atomic: a reference to a cell struct, made while the memory is in
// atomic use by anyone who holds a fractured borrow of the atomic permission (shared with other atomic accesses of the same size). Then what
// must be refused: memory in non-atomic use, a permission of another size, and no evidence that the address is valid.
#![allow(dead_code)]
#![allow(internal_features)]
#![feature(core_intrinsics)]
use std::cell::UnsafeCell;
use std::intrinsics::{self, AtomicOrdering as AO};
//@ use std::intrinsics::{atomic_points_to, atomic_inv_true, begin_atomic_place, end_atomic_place, atomic_access};

pub struct AU32 { v: UnsafeCell<u32> }
//@ pred <AU32>.own(t, a) = true;

/*@
pred_ctor slot(p: *u32)(;) = atomic_points_to::<u32>(p, 1, atomic_inv_true);
pred_ctor slot16(p: *u16)(;) = atomic_points_to::<u16>(p, 1, atomic_inv_true);
pred_ctor mem(p: *u32)(;) = *p |-> ?_;

lem valid_ref_address_of_ref<T>(r: *T, p: *T)
    req is_valid_ref_address(p) == true &*& ref_origin(r) == ref_origin(p);
    ens is_valid_ref_address(r) == true;
{
    ref_origin_min_addr((p as pointer).provenance);
    ref_origin_min_addr((r as pointer).provenance);
    ref_origin_max_addr((p as pointer).provenance);
    ref_origin_max_addr((r as pointer).provenance);
}
@*/

unsafe fn from_ptr_shared<'a>(ptr: *mut u32) -> &'a AU32
/*@
req [?q]lifetime_token('a) &*& [_]frac_borrow('a, slot(ptr)) &*& is_valid_ref_address(ptr as *AU32) == true &*&
    object_pointer_within_limits(ptr as *AU32, std::mem::size_of::<AU32>()) == true &*& std::mem::size_of::<AU32>() == std::mem::size_of::<u32>();
@*/
//@ ens [q]lifetime_token('a) &*& ref_origin(result) == ref_origin(ptr as *AU32) &*& [_]frac_borrow('a, ref_initialized_(result));
//@ on_unwind_ens false;
{
    //@ let l = ptr as *AU32;
    //@ let f = open_frac_borrow('a, slot(ptr), q);
    //@ open [f]slot(ptr)();
    //@ begin_atomic_place::<AU32, u32>(l, ptr);
    //@ let p = precreate_ref(l);
    //@ ref_init_perm_inv();
    //@ valid_ref_address_of_ref(p, l);
    //@ close_ref_initialized_AU32(p, 1);
    //@ close ref_place(l, place_atomic);
    let r = &*(ptr as *const AU32); //~atomic_place_ref
    //@ open ref_place(l, place_atomic);
    //@ end_atomic_place::<AU32, u32>(l);
    //@ close [f]slot(ptr)();
    //@ close_frac_borrow(f, slot(ptr));
    //@ close ref_initialized_::<AU32>(r)();
    //@ borrow('a, ref_initialized_(r));
    //@ full_borrow_into_frac('a, ref_initialized_(r));
    //@ leak borrow_end_token(_, _) &*& ref_init_perm(_, _);
    r
}

// Two references at the same time, from the same shared permission, and an atomic store between them through the permission.
unsafe fn two_users<'a>(ptr: *mut u32)
/*@
req [?q]lifetime_token('a) &*& [_]frac_borrow('a, slot(ptr)) &*& is_valid_ref_address(ptr as *AU32) == true &*&
    object_pointer_within_limits(ptr as *AU32, std::mem::size_of::<AU32>()) == true &*& std::mem::size_of::<AU32>() == std::mem::size_of::<u32>();
@*/
//@ ens [q]lifetime_token('a);
{
    let _a = from_ptr_shared::<'a>(ptr);
    //@ let f = open_frac_borrow('a, slot(ptr), q);
    //@ open [f]slot(ptr)();
    //@ close [f]atomic_access::<u32>(ptr, false, atomic_inv_true);
    intrinsics::atomic_store::<u32, { AO::Release }, false>(ptr, 7);
    //@ open [f]atomic_access::<u32>(ptr, false, atomic_inv_true);
    //@ close [f]slot(ptr)();
    //@ close_frac_borrow(f, slot(ptr));
    let _b = from_ptr_shared::<'a>(ptr);
}

// Refused: the memory is lent for non-atomic use, not in atomic use.
unsafe fn non_atomic<'a>(ptr: *mut u32)
/*@
req [?q]lifetime_token('a) &*& [_]frac_borrow('a, mem(ptr)) &*& is_valid_ref_address(ptr as *AU32) == true &*&
    object_pointer_within_limits(ptr as *AU32, std::mem::size_of::<AU32>()) == true &*& std::mem::size_of::<AU32>() == std::mem::size_of::<u32>();
@*/
//@ ens [q]lifetime_token('a);
{
    let _a = from_ptr_shared::<'a>(ptr); //~should_fail
}

// Refused: in atomic use at another size.
unsafe fn mixed_size<'a>(ptr: *mut u32)
/*@
req [?q]lifetime_token('a) &*& [_]frac_borrow('a, slot16(ptr as *u16)) &*& is_valid_ref_address(ptr as *AU32) == true &*&
    object_pointer_within_limits(ptr as *AU32, std::mem::size_of::<AU32>()) == true &*& std::mem::size_of::<AU32>() == std::mem::size_of::<u32>();
@*/
//@ ens [q]lifetime_token('a);
{
    let _a = from_ptr_shared::<'a>(ptr); //~should_fail
}

// Refused: nothing shows that the address is aligned (and not null) for an AU32.
unsafe fn misaligned<'a>(ptr: *mut u32)
/*@
req [?q]lifetime_token('a) &*& [_]frac_borrow('a, slot(ptr)) &*&
    object_pointer_within_limits(ptr as *AU32, std::mem::size_of::<AU32>()) == true &*& std::mem::size_of::<AU32>() == std::mem::size_of::<u32>();
@*/
//@ ens [q]lifetime_token('a);
{
    let _a = from_ptr_shared::<'a>(ptr); //~should_fail
}

// Refused: a non-atomic read while the memory is in atomic use.
unsafe fn read_while_shared<'a>(ptr: *mut u32) -> u32
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, slot(ptr));
//@ ens [q]lifetime_token('a);
{
    //@ let f = open_frac_borrow('a, slot(ptr), q);
    //@ open [f]slot(ptr)();
    //@ std::intrinsics::open_atomic_points_to(ptr); //~should_fail
    *ptr
}

fn main() {}
