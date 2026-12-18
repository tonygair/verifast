// An implicit shared reborrow `&*r` of an array behind a shared reference r (rustc makes one for `r.len()`, or to pass r on)
// asks for the array's share at some lifetime k, as the generated contract of a safe fn gives it, and a token for k
// (reborrow_array_ref_implicit in bin/rust/rust_belt/aliasing.rsspec), not for `ref_initialized_`, which no lemma makes from a
// share. Only if the element type has no UnsafeCell: a share of a type with a cell need not keep its memory (G258), so for other
// arrays, and for other reborrows, nothing changes.

#![allow(dead_code)]
#![feature(freeze)]
use std::alloc::{dealloc, Layout};
use std::cell::{Cell, UnsafeCell};
use std::marker::Freeze;

// An element type with a cell, and a share of its own that says only that the address is valid. That is allowed: init_ref_K
// proves, because close_ref_initialized_K asks no memory for the cell (G258).
pub struct K { v: UnsafeCell<u64> }
//@ pred <K>.own(t, s) = true;
//@ pred <K>.share(k, t, l) = is_valid_ref_address(l) == true;

/*@
lem points_to_valid_ref_address<T>(p: *T)
    req [?f](*p |-> ?v);
    ens [f](*p |-> v) &*& is_valid_ref_address(p) == true &*& object_pointer_within_limits(p, std::mem::size_of::<T>()) == true;
{
    points_to_limits(p);
    to_u8s_(p);
    from_u8s_(p);
}

lem merge_points_to<T>(p: *T)
    req *p |-> ?v;
    ens *p |-> v;
{
}

lem K_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *K)
    req lifetime_inclusion(k1, k) == true &*& [_]K_share(k, t, l);
    ens [_]K_share(k1, t, l);
{
    open K_share(k, t, l);
    close K_share(k1, t, l);
    leak K_share(k1, t, l);
}

lem K_share_full(k: lifetime_t, t: thread_id_t, l: *K)
    req atomic_mask(MaskTop) &*& full_borrow(k, K_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]K_share(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_m(q, k, K_full_borrow_content(t, l));
    open K_full_borrow_content(t, l)();
    points_to_valid_ref_address(l);
    close K_full_borrow_content(t, l)();
    close_full_borrow_m(K_full_borrow_content(t, l));
    leak full_borrow(_, _);
    close K_share(k, t, l);
    leak K_share(k, t, l);
}

lem init_ref_K(p: *K)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]K_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]K_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open K_share(k, t, x);
    ref_init_perm_inv();
    leak ref_init_perm(_, _);
    ref_origin_min_addr((p as pointer).provenance);
    ref_origin_max_addr((p as pointer).provenance);
    ref_origin_min_addr((x as pointer).provenance);
    ref_origin_max_addr((x as pointer).provenance);
    close_ref_initialized_K(p, 1);
    close K_share(k, t, p);
    leak K_share(k, t, p);
    close ref_initialized_::<K>(p)();
    borrow_m(k, ref_initialized_(p));
    full_borrow_into_frac_m(k, ref_initialized_(p));
    leak borrow_end_token(_, _);
}
@*/

unsafe fn takes_char_array<const N: usize>(a: &[char; N]) -> usize
//@ req true;
//@ ens true;
{
    0
}

unsafe fn takes_t_array<T, const N: usize>(a: &[T; N]) -> usize
//@ req true;
//@ ens true;
{
    0
}

unsafe fn takes_slice(s: &[u8]) -> usize
//@ req true;
//@ ens true;
{
    0
}

unsafe fn takes_array<const N: usize>(a: &[u8; N]) -> usize
//@ req true;
//@ ens true;
{
    0
}

unsafe fn takes_u32_ref(x: &u32)
//@ req true;
//@ ens true;
{
}

// Verified: a const generic N, passed on as an array. The share and the token are given back.
unsafe fn pass_const<'a, const N: usize>(r: &'a [u8; N]) -> usize
//@ req [_](<[u8; N]>.share('a, ?t, r)) &*& [?q]lifetime_token('a);
//@ ens [_](<[u8; N]>.share('a, t, r)) &*& [q]lifetime_token('a);
{
    takes_array(r)
}

// Verified: `[char; N]` with a const generic N.
unsafe fn pass_char_const<'a, const N: usize>(r: &'a [char; N]) -> usize
//@ req [_](<[char; N]>.share('a, ?t, r)) &*& [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
{
    takes_char_array(r)
}

fn safe_char_const<'a, const N: usize>(r: &'a [char; N]) -> usize {
    unsafe { takes_char_array(r) }
}

// Verified: a type parameter with a Freeze bound.
unsafe fn pass_freeze_t<'a, T: Freeze, const N: usize>(r: &'a [T; N]) -> usize
//@ req [_](<[T; N]>.share('a, ?t, r)) &*& [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
{
    takes_t_array(r)
}

// Verified: a fixed N, with a slice method.
unsafe fn len_fixed<'a>(r: &'a [u8; 4]) -> usize
//@ req [_](<[u8; 4]>.share('a, ?t, r)) &*& [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
{
    r.len()
}

// Verified: a fixed N, passed on as a slice.
unsafe fn pass_fixed<'a>(r: &'a [u8; 4]) -> usize
//@ req [_](<[u8; 4]>.share('a, ?t, r)) &*& [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
{
    takes_slice(r)
}

// Verified: N = 0.
unsafe fn pass_empty<'a>(r: &'a [u8; 0]) -> usize
//@ req [_](<[u8; 0]>.share('a, ?t, r)) &*& [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
{
    takes_slice(r)
}

// Verified: the share closed by the program from the address's validity and the elements' shares.
unsafe fn closed_share<'a>(r: &'a [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 4) &*& slice_ptr_valid::<u8>(r as *u8, 4) == true &*& [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
{
    //@ assert [?f]array_share::<u8>('a, t, r as *u8, 4);
    //@ close [f]Array_share::<u8, 4>()('a, t, r);
    r.len()
}

// Refused: the elements' shares alone, without the address's validity. For N = 0 they say nothing (array_share is true), so
// r could be null or misaligned: the reborrow, and a safe callee, assume it is not.
unsafe fn elems_only_empty<'a>(r: &'a [u8; 0]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 0) &*& [?q]lifetime_token('a);
//@ ens true;
{
    r.len() //~should_fail
}

unsafe fn elems_only<'a>(r: &'a [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 4) &*& [?q]lifetime_token('a);
//@ ens true;
{
    r.len() //~should_fail
}

// Refused: a safe fn taking `&[u32; 0]` called with a reference of which only the elements' shares are known.
fn safe_takes_empty_u32(r: &[u32; 0]) -> usize {
    0
}

unsafe fn call_safe_elems_only<'a>(r: &'a [u32; 0])
//@ req thread_token(?t) &*& [_]array_share::<u32>('a, t, r as *u32, 0) &*& [?q]lifetime_token('a);
//@ ens thread_token(t);
{
    safe_takes_empty_u32(r); //~should_fail
}

// Refused: a null `&[u32; 0]` made by unsafe code, passed to a safe fn. The elements' shares (none) hold at null, but the
// safe fn's generated contract asks for the array's share.
unsafe fn call_safe_null<'a>(r: &'a [u32; 0])
//@ req thread_token(?t) &*& r as *u32 as usize == 0 &*& [_]array_share::<u32>('a, t, r as *u32, 0) &*& [?q]lifetime_token('a);
//@ ens thread_token(t);
{
    safe_takes_empty_u32(r); //~should_fail
}

// Refused: a misaligned `&[u32; 0]` (address 2), likewise.
unsafe fn call_safe_misaligned<'a>(r: &'a [u32; 0])
//@ req thread_token(?t) &*& r as *u32 as usize == 2 &*& [_]array_share::<u32>('a, t, r as *u32, 0) &*& [?q]lifetime_token('a);
//@ ens thread_token(t);
{
    safe_takes_empty_u32(r); //~should_fail
}

// Refused: a misaligned `&[u32; 0]` cannot be given the array's share either.
/*@
lem close_misaligned(k: lifetime_t, t: thread_id_t, r: *[u32; 0])
    req r as *u32 as usize == 2;
    ens [_](<[u32; 0]>.share(k, t, r));
{
    close array_share::<u32>(k, t, r as *u32, 0);
    close Array_share::<u32, 0>()(k, t, r); //~should_fail
    leak Array_share::<u32, 0>()(k, t, r);
}
@*/

// Verified: a safe fn taking `&[u32; 0]` knows its address is valid: it can make a slice of it and pass it on.
fn safe_empty_knows_address(r: &[u32; 0]) -> bool {
    //@ open Array_share::<u32, 0>()(_, _, r);
    //@ assert slice_ptr_valid::<u32>(r as *u32, 0) == true;
    //@ assert r as *u32 as usize != 0;
    true
}

// Verified, without ghost code: safe fns. The generated contract gives the share and a token for 'a.
fn safe_const<'a, const N: usize>(r: &'a [u8; N]) -> usize {
    unsafe { takes_array(r) }
}

fn safe_fixed(r: &[u8; 4]) -> usize {
    r.len()
}

fn safe_empty(r: &[u8; 0]) -> usize {
    r.len()
}

// Verified: a token for a lifetime that 'a outlives is traded for one for 'a.
unsafe fn traded<'a, 'b>(r: &'a [u8; 4]) -> usize
//@ req [_](<[u8; 4]>.share('a, ?t, r)) &*& [?q]lifetime_token('b) &*& lifetime_inclusion('b, 'a) == true;
//@ ens [q]lifetime_token('b);
{
    //@ let q1 = lifetime_token_trade('b, q, 'a);
    let n = r.len();
    //@ lifetime_token_trade_back(q1, 'a);
    n
}

// Verified: a caller that holds the whole token for 'a passes a part on, and gets it back.
unsafe fn caller<'a>(r: &'a [u8; 4]) -> usize
//@ req [_](<[u8; 4]>.share('a, ?t, r)) &*& lifetime_token('a);
//@ ens lifetime_token('a);
{
    pass_const(r)
}

// Refused: no token.
unsafe fn no_token<'a>(r: &'a [u8; 4]) -> usize
//@ req [_](<[u8; 4]>.share('a, ?t, r));
//@ ens true;
{
    r.len() //~should_fail
}

// Refused: the lifetime has ended.
unsafe fn ended<'a>(r: &'a [u8; 4]) -> usize
//@ req [_](<[u8; 4]>.share('a, ?t, r)) &*& lifetime_token('a);
//@ ens true;
{
    //@ end_lifetime('a);
    r.len() //~should_fail
}

// Refused: N = 0, and the lifetime has ended.
unsafe fn ended_empty<'a>(r: &'a [u8; 0]) -> usize
//@ req [_](<[u8; 0]>.share('a, ?t, r)) &*& lifetime_token('a);
//@ ens true;
{
    //@ end_lifetime('a);
    r.len() //~should_fail
}

// Refused: the share is at another lifetime than the token.
unsafe fn other_lifetime<'a, 'b>(r: &'a [u8; 4]) -> usize
//@ req [_](<[u8; 4]>.share('a, ?t, r)) &*& [?q]lifetime_token('b);
//@ ens true;
{
    r.len() //~should_fail
}

// Refused: no share.
unsafe fn no_share<'a>(r: &'a [u8; 4]) -> usize
//@ req [?q]lifetime_token('a);
//@ ens true;
{
    r.len() //~should_fail
}

// Refused: the share is of fewer elements (and is the elements' shares only).
unsafe fn short_share<'a>(r: &'a [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 3) &*& [?q]lifetime_token('a);
//@ ens true;
{
    r.len() //~should_fail
}

// Refused: the reborrow gives no chunk.
unsafe fn no_new_chunk<'a>(r: &'a [u8; 4]) -> usize
//@ req [_](<[u8; 4]>.share('a, ?t, r)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    let n = r.len();
    //@ assert [_]frac_borrow(_, ref_initialized_(r)); //~should_fail
    n
}

// Refused: a reference r made from a raw pointer, given back (end_ref_readonly), the array written through the pointer, and
// then `r.len()`. Undefined behaviour: the write disables r, and the reborrow reads through it. There is no share to give.
fn after_write() -> usize
//@ req true;
//@ ens true;
{
    let mut a = [1u8, 2, 3, 4];
    let p: *mut [u8; 4] = &raw mut a;
    unsafe {
        //@ array_to_Array::<u8, 4>(p);
        //@ let x = precreate_ref::<[u8; 4]>(p);
        //@ init_ref_readonly(x, 1/2);
        let r: &[u8; 4] = &*p;
        //@ end_ref_readonly(r);
        //@ Array_to_array::<u8, 4>(p);
        (*p)[0] = 9;
        r.len() //~should_fail
    }
}

// Unchanged: a shared borrow of an array behind a `&mut` is a reference creation, which the share and the token do not give.
unsafe fn behind_mut<'a>(r: &'a mut [u8; 4]) -> usize
//@ req [_](<[u8; 4]>.share('a, ?t, r)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    r.len() //~should_fail
}

// Unchanged: an explicit reborrow still asks for ref_initialized.
unsafe fn explicit<'a>(r: &'a [u8; 4]) -> usize
//@ req [_](<[u8; 4]>.share('a, ?t, r)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    let s: &[u8; 4] = &*r; //~should_fail
    s.len()
}

// Unchanged: a type parameter without a Freeze bound can be a cell, so its share is not enough.
unsafe fn generic_t<'a, T, const N: usize>(r: &'a [T; N]) -> usize
//@ req [_](<[T; N]>.share('a, ?t, r)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    takes_t_array(r) //~should_fail
}

// Unchanged: an array of cells. Its share is not enough.
unsafe fn cell_elems<'a>(r: &'a [Cell<u8>; 4]) -> usize
//@ req [_](<[std::cell::Cell<u8>; 4]>.share('a, ?t, r)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    r.len() //~should_fail
}

// Refused (the break of the rule without the restriction to element types without a cell): a reference r to `[K; 1]` is made
// while the memory is there, given back, and the memory freed. A share of K at r, from r's address alone, at a fresh lifetime,
// would give the elements' shares and a token; `r.len()` then reborrows a dangling reference. An array of K keeps
// reborrow_ref_implicit, which asks for ref_initialized_ of r itself.
unsafe fn cell_elem_freed(p: *mut u8, layout: Layout) -> usize
/*@ req thread_token(?t) &*& ((p as *[K; 1]) as *K) as *u8 == p &*& *(p as *[K; 1]) |-> ?v &*&
        std::alloc::alloc_block(p, layout) &*& layout.size() == std::mem::size_of::<K>(); @*/
//@ ens thread_token(t);
{
    let a = p as *const [K; 1];
    //@ Array_to_array::<K, 1>(a);
    //@ open array::<K>(a as *K, 1, ?es);
    //@ points_to_valid_ref_address(a as *K);
    //@ close array::<K>(a as *K, 1, es);
    //@ array_to_Array::<K, 1>(a);
    //@ let x = precreate_ref::<[K; 1]>(a);
    //@ ref_init_perm_inv::<[K; 1]>();
    //@ ref_origin_min_addr((x as pointer).provenance);
    //@ ref_origin_max_addr((x as pointer).provenance);
    //@ ref_origin_min_addr((a as pointer).provenance);
    //@ ref_origin_max_addr((a as pointer).provenance);
    //@ init_ref_readonly(x, 1/2);
    let r: &[K; 1] = &*a;
    //@ assert is_valid_ref_address::<K>(r as *K) == true;
    //@ end_ref_readonly(r);
    //@ merge_points_to(a);
    //@ Array_to_array::<K, 1>(a);
    //@ open array::<K>(a as *K, 1, _);
    //@ open array::<K>(a as *K + 1, 0, _);
    //@ to_u8s_::<K>(a as *K);
    dealloc(p, layout);
    //@ let k = begin_lifetime();
    //@ close K_share(k, t, r as *K);
    //@ leak K_share(k, t, r as *K);
    //@ close array_share::<K>(k, t, r as *K + 1, 0);
    //@ leak array_share::<K>(k, t, r as *K + 1, 0);
    //@ close array_share::<K>(k, t, r as *K, 1);
    //@ leak array_share::<K>(k, t, r as *K, 1);
    let n = r.len(); //~should_fail
    //@ end_lifetime(k);
    n
}

// Unchanged: an implicit reborrow of a value that is not an array still asks for ref_initialized_.
unsafe fn not_an_array<'a>(x: &'a u32)
//@ req [_]u32_share('a, ?t, x) &*& [?q]lifetime_token('a);
//@ ens true;
{
    takes_u32_ref(x) //~should_fail
}

fn main() {}
