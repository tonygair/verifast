// Ch7 (DRAFT, no ruling, 2026-12-23). A shared reference to a struct with an UnsafeCell in it, made from a raw pointer while others may be accessing
// the memory atomically (//~atomic_place_ref, create_ref_cell_struct_atomic in aliasing.rsspec, begin_atomic_place in std/lib.rsspec).
#![allow(dead_code)]
//@ use std::intrinsics::{atomic_points_to, atomic_place_token, begin_atomic_place, end_atomic_place, open_atomic_points_to};
use std::cell::UnsafeCell;

pub struct S { c: UnsafeCell<u16> }
//@ pred <S>.own(t, s) = true;

// The last two bytes are outside the UnsafeCell.
#[repr(align(4))]
pub struct A { c: UnsafeCell<u16> }
//@ pred <A>.own(t, s) = true;

/*@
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

// Any part of the atomic permission is enough, and it comes back.
unsafe fn ok(p: *const S)
/*@
req [?f]atomic_points_to::<u16>(p as *u16, 1, ?inv_) &*& is_valid_ref_address(p) == true &*&
    object_pointer_within_limits(p, std::mem::size_of::<S>()) == true &*& std::mem::size_of::<S>() <= std::mem::size_of::<u16>();
@*/
//@ ens [f]atomic_points_to::<u16>(p as *u16, 1, inv_);
{
    //@ begin_atomic_place::<S, u16>(p, p as *u16);
    //@ let r = precreate_ref(p);
    //@ ref_init_perm_inv();
    //@ valid_ref_address_of_ref(r, p);
    //@ close_ref_initialized_S(r, 1);
    //@ close ref_place(p, place_atomic);
    let _r: &S = &*p; //~atomic_place_ref
    //@ open ref_place(p, place_atomic);
    //@ end_atomic_place::<S, u16>(p);
    //@ leak ref_init_perm(_, _) &*& ref_initialized(_);
}

// The same with a part of the ordinary memory.
unsafe fn ok_memory(p: *const S)
//@ req [?g](*p |-?-> ?v) &*& is_valid_ref_address(p) == true;
//@ ens [g](*p |-?-> v);
{
    //@ let r = precreate_ref(p);
    //@ ref_init_perm_inv();
    //@ valid_ref_address_of_ref(r, p);
    //@ close_ref_initialized_S(r, 1);
    //@ close ref_place(p, place_memory(g, v));
    let _r: &S = &*p; //~atomic_place_ref
    //@ open ref_place(p, place_memory(g, v));
    //@ leak ref_init_perm(_, _) &*& ref_initialized(_);
}

// Without the marker, ordinary memory is needed.
unsafe fn no_marker(p: *const S)
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r) &*& atomic_place(p);
//@ ens ref_initialized(r) &*& atomic_place(p);
{
    let _r: &S = &*p; //~should_fail
}

// With the marker, still something is needed: atomic_place_ref_nothing.rs (one directive per line).

// The padding is ordinary memory, which an atomic permission for the cell doesn't give ..
unsafe fn padding(p: *const A)
//@ req atomic_place(p) &*& is_valid_ref_address(p) == true;
//@ ens true;
{
    //@ let r = precreate_ref(p);
    //@ ref_init_perm_inv();
    //@ valid_ref_address_of_ref(r, p);
    //@ open_ref_init_perm_A(r);
    //@ close_ref_initialized_A(r); //~should_fail
    //@ close ref_place(p, place_atomic);
    let _r: &A = &*p; //~atomic_place_ref
}

/*@

// A permission for a type without bytes shows no memory.
lem no_bytes<T>(p: *T)
    req atomic_points_to::<()>(p as *(), 1, ?inv_) &*& object_pointer_within_limits(p, std::mem::size_of::<T>()) == true &*& std::mem::size_of::<T>() == 0;
    ens atomic_place(p) &*& atomic_place_token::<T, ()>(p, p as *(), 1, inv_);
{
    begin_atomic_place::<T, ()>(p, p as *()); //~should_fail
}

// Atomic memory somewhere else.
lem other_address(p: *S, s: *u16)
    req atomic_points_to::<u16>(s, 1, ?inv_) &*& object_pointer_within_limits(p, std::mem::size_of::<S>()) == true &*& std::mem::size_of::<S>() <= std::mem::size_of::<u16>();
    ens atomic_place(p) &*& atomic_place_token::<S, u16>(p, s, 1, inv_);
{
    begin_atomic_place::<S, u16>(p, s); //~should_fail
}

// The same address and origin, but another pointer: for example, one made from a `&u16`.
lem same_origin(p: *S, s: *u16)
    req atomic_points_to::<u16>(s, 1, ?inv_) &*& ref_origin(p) as pointer == ref_origin(s) as pointer &*&
        object_pointer_within_limits(p, std::mem::size_of::<S>()) == true &*& std::mem::size_of::<S>() <= std::mem::size_of::<u16>();
    ens atomic_place(p) &*& atomic_place_token::<S, u16>(p, s, 1, inv_);
{
    begin_atomic_place::<S, u16>(p, s); //~should_fail
}

// Mixed sizes: the struct is larger than the atomic permission.
lem larger_than_slot(p: *S)
    req atomic_points_to::<u8>(p as *u8, 1, ?inv_) &*& object_pointer_within_limits(p, std::mem::size_of::<S>()) == true &*& std::mem::size_of::<S>() == 2;
    ens atomic_place(p) &*& atomic_place_token::<S, u8>(p, p as *u8, 1, inv_);
{
    begin_atomic_place::<S, u8>(p, p as *u8); //~should_fail
}

// Nothing is known about the size of the struct.
lem unknown_size(p: *S)
    req atomic_points_to::<u16>(p as *u16, 1, ?inv_) &*& object_pointer_within_limits(p, std::mem::size_of::<S>()) == true;
    ens atomic_place(p) &*& atomic_place_token::<S, u16>(p, p as *u16, 1, inv_);
{
    begin_atomic_place::<S, u16>(p, p as *u16); //~should_fail
}

// Nothing is known about the limits of the pointer.
lem no_limits(p: *S)
    req atomic_points_to::<u16>(p as *u16, 1, ?inv_) &*& std::mem::size_of::<S>() <= std::mem::size_of::<u16>();
    ens atomic_place(p) &*& atomic_place_token::<S, u16>(p, p as *u16, 1, inv_);
{
    begin_atomic_place::<S, u16>(p, p as *u16); //~should_fail
}

// Only a part of the memory is behind the permission, so it may be read-only memory.
lem read_only(p: *S)
    req atomic_points_to::<u16>(p as *u16, 1/2, ?inv_) &*& object_pointer_within_limits(p, std::mem::size_of::<S>()) == true &*& std::mem::size_of::<S>() <= std::mem::size_of::<u16>();
    ens atomic_place(p) &*& atomic_place_token::<S, u16>(p, p as *u16, 1, inv_);
{
    begin_atomic_place::<S, u16>(p, p as *u16); //~should_fail
}

// Ordinary memory, lent for non-atomic use by others, is no atomic permission.
lem not_atomic(p: *S)
    req [1/2](*(p as *u16) |-> ?v) &*& object_pointer_within_limits(p, std::mem::size_of::<S>()) == true &*& std::mem::size_of::<S>() <= std::mem::size_of::<u16>();
    ens atomic_place(p);
{
    begin_atomic_place::<S, u16>(p, p as *u16); //~should_fail
}

// What is put aside is not the permission: the memory cannot be had back while it is.
lem still_open(p: *S)
    req atomic_points_to::<u16>(p as *u16, 1, ?inv_) &*& object_pointer_within_limits(p, std::mem::size_of::<S>()) == true &*& std::mem::size_of::<S>() <= std::mem::size_of::<u16>();
    ens atomic_place(p) &*& atomic_place_token::<S, u16>(p, p as *u16, 1, inv_) &*& *(p as *u16) |-> ?_;
{
    begin_atomic_place::<S, u16>(p, p as *u16);
    open_atomic_points_to(p as *u16); //~should_fail
}

// Nor can it be taken back twice.
lem twice(p: *S)
    req atomic_place(p) &*& atomic_place_token::<S, u16>(p, ?s, ?f, ?inv_);
    ens [f]atomic_points_to::<u16>(s, 1, inv_) &*& [f]atomic_points_to::<u16>(s, 1, inv_);
{
    end_atomic_place::<S, u16>(p);
    end_atomic_place::<S, u16>(p); //~should_fail
}

// A place needs some memory.
lem no_memory(p: *S)
    req true;
    ens ref_place(p, place_memory(0, none));
{
    close ref_place(p, place_memory(0, none)); //~should_fail
}

@*/

fn main() {}
