// A shared slice whose elements are or have UnsafeCells, made from a raw pointer, needs (a fraction of) the memory of all its elements (G258).
// Known limits, not tested here: generic code (`&*x` where x: *const [T] and T has an UnsafeCell), and a reborrow `&*r` after the memory is gone.
#![allow(dead_code)]
use std::alloc::{dealloc, Layout};
//@ use std::alloc::alloc_block;
use std::cell::UnsafeCell;

pub struct S { c: UnsafeCell<u16> }
//@ pred <S>.own(t, s) = true;
pub struct Outer { s: S }
//@ pred <Outer>.own(t, s) = true;
struct Wrap<T> { v: T }
pub struct Ptr { p: *const UnsafeCell<u16> }
//@ pred <Ptr>.own(t, s) = true;

/*@
lem evidence(r: *S, p: *S)
    req ref_init_perm::<S>(r, p) &*& ref_origin(r) == ref_origin(p) &*& (r as pointer).address == (p as pointer).address &*& is_valid_ref_address(p) == true;
    ens ref_init_perm::<S>(r, p) &*& ref_initialized::<S>(r);
{
    ref_init_perm_inv::<S>();
    ref_origin_min_addr((p as pointer).provenance);
    ref_origin_min_addr((r as pointer).provenance);
    ref_origin_max_addr((p as pointer).provenance);
    ref_origin_max_addr((r as pointer).provenance);
    close_ref_initialized_S(r, 1);
}
@*/

// The memory is freed between the lemma and the creation of the slice.
unsafe fn freed(x: *mut [S], layout: Layout)
//@ req x.len() == 1 &*& *(x as *S) |-> ?s &*& is_valid_ref_address(x as *S) == true &*& slice_ptr_valid::<S>(x as *S, 1) == true &*& alloc_block(x as *u8, layout) &*& layout.size() == std::mem::size_of::<S>();
//@ ens true;
{
    let p = x as *mut S;
    //@ let r = precreate_slice_ref::<S>(p, 1);
    //@ open slice_ref_init_perm::<S>(r, p, 1);
    //@ open slice_ref_init_perm::<S>(r + 1, p + 1, 0);
    //@ evidence(r, p);
    //@ close slice_ref_initialized::<S>(r + 1, 0);
    //@ close slice_ref_initialized::<S>(r, 1);
    //@ to_u8s_(p);
    dealloc(p as *mut u8, layout);
    let _r: &[S] = &*x; //~should_fail
    //@ leak ref_init_perm(_, _) &*& slice_ref_initialized(_, _);
}

// The same without the dealloc.
unsafe fn live(x: *mut [S])
//@ req x.len() == 1 &*& [?f](*(x as *S) |-> ?s) &*& is_valid_ref_address(x as *S) == true &*& slice_ptr_valid::<S>(x as *S, 1) == true;
//@ ens [f](*(x as *S) |-?-> _);
{
    //@ let p = x as *S;
    //@ let r = precreate_slice_ref::<S>(p, 1);
    //@ open slice_ref_init_perm::<S>(r, p, 1);
    //@ open slice_ref_init_perm::<S>(r + 1, p + 1, 0);
    //@ evidence(r, p);
    //@ close slice_ref_initialized::<S>(r + 1, 0);
    //@ close slice_ref_initialized::<S>(r, 1);
    //@ close [f]array_::<S>(p + 1, 0, _);
    //@ close [f]array_::<S>(p, 1, _);
    // Since reborrow-req: the assignment reborrows the new reference, and for it the proof holds only slice_ref_initialized::<S>, which
    // for elements that are UnsafeCells shows no memory (G258); the memory is at p, under another provenance. Refused.
    let _r: &[S] = &*x; //~should_fail
    //@ open [f]array_::<S>(p, 1, _);
    //@ open [f]array_::<S>(p + 1, 0, _);
    //@ leak ref_init_perm(_, _) &*& slice_ref_initialized(_, _);
}

unsafe fn empty(x: *mut [S])
//@ req x.len() == 0 &*& slice_ptr_valid::<S>(x as *S, 0) == true;
//@ ens true;
{
    //@ let p = x as *S;
    //@ let r = precreate_slice_ref::<S>(p, 0);
    //@ open slice_ref_init_perm::<S>(r, p, 0);
    //@ close slice_ref_initialized::<S>(r, 0);
    //@ close array_::<S>(p, 0, _);
    let _r: &[S] = &*x;
    //@ open array_::<S>(p, 0, _);
    //@ leak slice_ref_initialized(_, _);
}

// Any length.
unsafe fn no_memory(x: *const [S])
//@ req slice_ref_precreated_token(x as *S, x.len(), ?r) &*& slice_ref_initialized::<S>(r, x.len()) &*& slice_ptr_valid::<S>(x as *S, x.len()) == true;
//@ ens slice_ref_initialized::<S>(r, x.len());
{
    let _r: &[S] = &*x; //~should_fail
}

unsafe fn with_fraction(x: *const [S])
//@ req slice_ref_precreated_token(x as *S, x.len(), ?r) &*& slice_ref_initialized::<S>(r, x.len()) &*& slice_ptr_valid::<S>(x as *S, x.len()) == true &*& [1/3](x as *S)[..x.len()] |-> ?vs;
//@ ens slice_ref_initialized::<S>(r, x.len()) &*& [1/3](x as *S)[..x.len()] |-?-> _;
{
    //@ array_to_array_(x as *S);
    // Since reborrow-req: refused, as in `live` (the new reference's only evidence is slice_ref_initialized::<S>).
    let _r: &[S] = &*x; //~should_fail
}

// The memory of all elements but the last one.
unsafe fn all_but_last(x: *const [S])
//@ req 1 <= x.len() &*& slice_ref_precreated_token(x as *S, x.len(), ?r) &*& slice_ref_initialized::<S>(r, x.len()) &*& slice_ptr_valid::<S>(x as *S, x.len()) == true &*& [1/3](x as *S)[..x.len() - 1] |-?-> ?vs;
//@ ens slice_ref_initialized::<S>(r, x.len()) &*& [1/3](x as *S)[..x.len() - 1] |-?-> vs;
{
    let _r: &[S] = &*x; //~should_fail
}

// The memory of all elements but the first one.
unsafe fn all_but_first(x: *const [S])
//@ req 1 <= x.len() &*& slice_ref_precreated_token(x as *S, x.len(), ?r) &*& slice_ref_initialized::<S>(r, x.len()) &*& slice_ptr_valid::<S>(x as *S, x.len()) == true &*& [1/3](x as *S + 1)[..x.len() - 1] |-?-> ?vs;
//@ ens slice_ref_initialized::<S>(r, x.len()) &*& [1/3](x as *S + 1)[..x.len() - 1] |-?-> vs;
{
    let _r: &[S] = &*x; //~should_fail
}

// A contract can't name the type UnsafeCell<u16>, so `p` gives it.
unsafe fn no_memory_cells(p: *const UnsafeCell<u16>, x: *const [UnsafeCell<u16>])
//@ req x as pointer == p as pointer &*& slice_ref_precreated_token(p, x.len(), ?r) &*& slice_ref_initialized(r, x.len()) &*& slice_ptr_valid(p, x.len()) == true;
//@ ens slice_ref_initialized(r, x.len());
{
    let _r: &[UnsafeCell<u16>] = &*x; //~should_fail
}

unsafe fn no_memory_nested(x: *const [Outer])
//@ req slice_ref_precreated_token(x as *Outer, x.len(), ?r) &*& slice_ref_initialized::<Outer>(r, x.len()) &*& slice_ptr_valid::<Outer>(x as *Outer, x.len()) == true;
//@ ens slice_ref_initialized::<Outer>(r, x.len());
{
    let _r: &[Outer] = &*x; //~should_fail
}

unsafe fn no_memory_arrays(x: *const [[S; 2]])
//@ req slice_ref_precreated_token(x as *[S; 2], x.len(), ?r) &*& slice_ref_initialized::<[S; 2]>(r, x.len()) &*& slice_ptr_valid::<[S; 2]>(x as *[S; 2], x.len()) == true;
//@ ens slice_ref_initialized::<[S; 2]>(r, x.len());
{
    let _r: &[[S; 2]] = &*x; //~should_fail
}

// Here only the type argument has the UnsafeCell.
unsafe fn no_memory_argument(x: *const [Wrap<S>])
//@ req slice_ref_precreated_token(x as *Wrap<S>, x.len(), ?r) &*& slice_ref_initialized::<Wrap<S>>(r, x.len()) &*& slice_ptr_valid::<Wrap<S>>(x as *Wrap<S>, x.len()) == true;
//@ ens slice_ref_initialized::<Wrap<S>>(r, x.len());
{
    let _r: &[Wrap<S>] = &*x; //~should_fail
}

// Elements with a pointer to an UnsafeCell have no UnsafeCell in their own memory. The rule is create_slice_ref, as before.
unsafe fn only_pointers(x: *const [Ptr])
//@ req slice_ref_precreated_token(x as *Ptr, x.len(), ?r) &*& slice_ref_initialized::<Ptr>(r, x.len()) &*& slice_ptr_valid::<Ptr>(x as *Ptr, x.len()) == true;
//@ ens slice_ref_initialized::<Ptr>(r, x.len());
{
    let _r: &[Ptr] = &*x;
}

fn main() {}
