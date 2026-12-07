// SOUNDNESS (G258). All bytes of S are in an UnsafeCell, and its share only says that the address is valid. `dangling` is a safe function that returns a
// reference to a dead local of `early`. Everything here could be proved, until VeriFast asked for S_share_memory: from the share, some of the memory of S
// can be reached. The same for W, where the UnsafeCell is inside an array of a field, and for Z, where the memory that is shown has no bytes.
#![allow(dead_code)]
use std::cell::UnsafeCell;
pub struct S { v: UnsafeCell<u64> }
//@ pred <S>.own(t, s) = true;
//@ pred <S>.share(k, t, l) = is_valid_ref_address(ref_origin(l)) == true;

/*@
lem points_to_valid_ref_address<T>(p: *T)
    req *p |-> ?v;
    ens *p |-> v &*& is_valid_ref_address(p) == true;
{
    points_to_limits(p);
    to_u8s_(p);
    from_u8s_(p);
}

lem valid_ref_address_of_ref<T>(r: *T, p: *T)
    req is_valid_ref_address(p) == true &*& ref_origin(r) == ref_origin(p);
    ens is_valid_ref_address(r) == true;
{
    ref_origin_min_addr((p as pointer).provenance);
    ref_origin_min_addr((r as pointer).provenance);
    ref_origin_max_addr((p as pointer).provenance);
    ref_origin_max_addr((r as pointer).provenance);
}

lem S_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *S)
    req lifetime_inclusion(k1, k) == true &*& [_]S_share(k, t, l);
    ens [_]S_share(k1, t, l);
{
    open S_share(k, t, l);
    close S_share(k1, t, l);
    leak S_share(k1, t, l);
}

lem S_share_full(k: lifetime_t, t: thread_id_t, l: *S)
    req atomic_mask(MaskTop) &*& full_borrow(k, S_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]S_share(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_m(q, k, S_full_borrow_content(t, l));
    open S_full_borrow_content(t, l)();
    points_to_valid_ref_address(l);
    close S_full_borrow_content(t, l)();
    close_full_borrow_m(S_full_borrow_content(t, l));
    leak full_borrow(_, _);
    close S_share(k, t, l);
    leak S_share(k, t, l);
}

lem init_ref_S(p: *S)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]S_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]S_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open S_share(k, t, x);
    ref_init_perm_inv();
    leak ref_init_perm(_, _);
    ref_origin_min_addr((p as pointer).provenance);
    ref_origin_max_addr((p as pointer).provenance);
    close_ref_initialized_S(p, 1);
    close S_share(k, t, p);
    leak S_share(k, t, p);
    close ref_initialized_::<S>(p)();
    borrow_m(k, ref_initialized_(p));
    full_borrow_into_frac_m(k, ref_initialized_(p));
    leak borrow_end_token(_, _);
}

lem S_share_memory(k: lifetime_t, t: thread_id_t, l: *S)
    req atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]S_share(k, t, l);
    ens exists::<i32>(?i) &*& if i == 0 { place_has_memory(ref_origin(l)) } else { if i == 1 { field_has_memory(&(*ref_origin(l)).v) } else { false } };
{
    open S_share(k, t, l);
    leak atomic_mask(_) &*& thread_token(_) &*& [_]lifetime_token(k);
    close exists::<i32>(0);
    close exists(false);
    close place_has_memory(ref_origin(l)); //~should_fail
}
@*/

unsafe fn rd<U: Copy, T: Copy>(q: *mut U) -> T
//@ req *(q as *T) |-> ?v;
//@ ens *(q as *T) |-> v &*& result == v;
//@ on_unwind_ens false;
{
    *(q as *mut T)
}

unsafe fn early<'a>() -> &'a S
//@ req thread_token(?t) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [_](<S>.share)('a, t, result) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& [_]ref_initialized(result);
//@ on_unwind_ens false;
{
    let p: &'a S;
    {
        let mut s = S { v: UnsafeCell::new(7) };
        //@ points_to_valid_ref_address(&s);
        //@ let r = precreate_ref(&s);
        //@ ref_init_perm_inv();
        //@ valid_ref_address_of_ref(r, &s);
        //@ close_ref_initialized_S(r, 1);
        //@ leak ref_init_perm(_, _);
        let mut k = &s;
        p = rd(&raw mut k);
    }
    //@ close ref_initialized_::<S>(r)();
    //@ borrow('a, ref_initialized_(r));
    //@ leak borrow_end_token('a, ref_initialized_(r));
    //@ full_borrow_into_frac('a, ref_initialized_(r));
    //@ close <S>.share('a, t, r);
    //@ leak <S>.share('a, t, r);
    //@ close_ref_initialized_S(r, 1);
    //@ leak ref_initialized(r);
    p
}

pub fn dangling<'a>() -> &'a S {
    unsafe { early/*@::<'a>@*/() }
}

// The UnsafeCell is in an array, in a field. The lemmas that do not matter here are assumed.
pub struct W { a: [S; 2], u: () }
//@ pred <W>.own(t, w) = true;
//@ pred <W>.share(k, t, l) = is_valid_ref_address(ref_origin(l)) == true;

/*@
lem W_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *W)
    req lifetime_inclusion(k1, k) == true &*& [_]W_share(k, t, l);
    ens [_]W_share(k1, t, l);
{
    assume(false);
}

lem W_share_full(k: lifetime_t, t: thread_id_t, l: *W)
    req atomic_mask(MaskTop) &*& full_borrow(k, W_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]W_share(k, t, l) &*& [q]lifetime_token(k);
{
    assume(false);
}

lem init_ref_W(p: *W)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]W_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]W_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false);
}

lem W_share_memory(k: lifetime_t, t: thread_id_t, l: *W)
    req atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]W_share(k, t, l);
    ens exists::<i32>(?i) &*& if i == 0 { place_has_memory(ref_origin(l)) } else { if i == 1 { field_has_memory(&(*ref_origin(l)).a) } else { false } };
{
    open W_share(k, t, l);
    leak atomic_mask(_) &*& thread_token(_) &*& [_]lifetime_token(k);
    close exists::<i32>(1);
    close exists(false);
    close place_has_memory(&(*ref_origin(l)).a); //~should_fail
}
@*/

// The memory of the field z can always be had, because it has no bytes.
pub struct Z { v: UnsafeCell<u64>, z: [u64; 0] }
//@ pred <Z>.own(t, z) = true;
//@ pred <Z>.share(k, t, l) = is_valid_ref_address(ref_origin(l)) == true &*& is_valid_ref_address(&(*ref_origin(l)).z) == true;

/*@
lem Z_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Z)
    req lifetime_inclusion(k1, k) == true &*& [_]Z_share(k, t, l);
    ens [_]Z_share(k1, t, l);
{
    assume(false);
}

lem Z_share_full(k: lifetime_t, t: thread_id_t, l: *Z)
    req atomic_mask(MaskTop) &*& full_borrow(k, Z_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]Z_share(k, t, l) &*& [q]lifetime_token(k);
{
    assume(false);
}

lem init_ref_Z(p: *Z)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Z_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Z_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false);
}

lem no_bytes<T>(p: *T)
    req is_valid_ref_address(p) == true;
    ens *p |-?-> _ &*& std::mem::size_of::<T>() == 0;
{
    assume(std::mem::size_of::<T>() == 0); // True for [u64; 0], but VeriFast does not know it.
    close array_::<u8>(p as *u8, std::mem::size_of::<T>(), nil);
    from_u8s_(p);
}

lem Z_share_memory(k: lifetime_t, t: thread_id_t, l: *Z)
    req atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]Z_share(k, t, l);
    ens exists::<i32>(?i) &*&
        if i == 0 { place_has_memory(ref_origin(l)) } else {
        if i == 1 { field_has_memory(&(*ref_origin(l)).v) } else {
        if i == 2 { field_has_memory(&(*ref_origin(l)).z) } else { false } } };
{
    open Z_share(k, t, l);
    leak atomic_mask(_) &*& thread_token(_) &*& [_]lifetime_token(k);
    let z = &(*ref_origin(l)).z;
    close exists::<i32>(2);
    no_bytes(z);
    close exists(false);
    close place_has_memory(z);
    close field_has_memory(z); //~should_fail
}
@*/

// The memory is too small for a Big. Its first field is there, so Big_share_memory could be proved. But is_valid_ref_address asks for the end of Big too.
pub struct Big { v: UnsafeCell<u64>, w: UnsafeCell<u64> }
//@ pred <Big>.own(t, b) = true;

/*@
lem too_small(p: *u64)
    req *p |-> ?v;
    ens *p |-> v &*& is_valid_ref_address(p as *Big) == true; //~should_fail
{
    points_to_valid_ref_address(p);
    assume(std::mem::align_of::<Big>() == std::mem::align_of::<u64>());
    assert pointer_within_limits(p as *Big) == true && p as usize % std::mem::align_of::<Big>() == 0 && p as usize != 0; // All but the end
}
@*/

fn main() {
    //@ produce_lifetime_token_static();
    let _r = dangling();
}
