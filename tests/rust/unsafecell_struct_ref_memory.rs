// A reference to a struct, array or tuple with an UnsafeCell in it, made from a raw pointer, needs (a fraction of) the memory (G258).
// Known limits, not tested here: generic code (`&*p` where p: *const T and T has an UnsafeCell), and a reborrow `&*r` after the memory is gone.
#![allow(dead_code)]
use std::alloc::{dealloc, Layout};
//@ use std::alloc::alloc_block;
use std::cell::UnsafeCell;
use std::mem::ManuallyDrop;

pub struct S { c: UnsafeCell<u16> }
//@ pred <S>.own(t, s) = true;
pub struct Outer { s: S }
//@ pred <Outer>.own(t, s) = true;
pub struct WithArray { a: [S; 1] }
//@ pred <WithArray>.own(t, s) = true;
pub struct Manual { c: ManuallyDrop<UnsafeCell<u16>> }
//@ pred <Manual>.own(t, s) = true;
struct G<T> { v: UnsafeCell<T> }
struct Wrap<T> { v: T }
pub struct Ptr { p: *const UnsafeCell<u16> }
//@ pred <Ptr>.own(t, s) = true;

unsafe fn no_memory(p: *const S)
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r);
//@ ens ref_initialized(r);
{
    let _r: &S = &*p; //~should_fail
}

unsafe fn no_memory_nested(p: *const Outer)
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r);
//@ ens ref_initialized(r);
{
    let _r: &Outer = &*p; //~should_fail
}

unsafe fn no_memory_manual(p: *const Manual)
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r);
//@ ens ref_initialized(r);
{
    let _r: &Manual = &*p; //~should_fail
}

unsafe fn no_memory_generic<T>(p: *const G<T>)
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r);
//@ ens ref_initialized(r);
{
    let _r: &G<T> = &*p; //~should_fail
}

// Here only the type argument has the UnsafeCell.
unsafe fn no_memory_argument(p: *const Wrap<S>)
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r);
//@ ens ref_initialized(r);
{
    let _r: &Wrap<S> = &*p; //~should_fail
}

unsafe fn no_memory_field(p: *const Outer)
//@ req ref_precreated_token(&(*p).s, ?r) &*& ref_initialized(r);
//@ ens ref_initialized(r);
{
    let _r: &S = &(*p).s; //~should_fail
}

unsafe fn no_memory_array(p: *const [S; 1])
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r);
//@ ens ref_initialized(r);
{
    let _r: &[S; 1] = &*p; //~should_fail
}

unsafe fn no_memory_tuple(p: *const (u16, S))
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r);
//@ ens ref_initialized(r);
{
    let _r: &(u16, S) = &*p; //~should_fail
}

unsafe fn no_memory_array_field(p: *const WithArray)
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r);
//@ ens ref_initialized(r);
{
    let _r: &WithArray = &*p; //~should_fail
}

unsafe fn no_memory_array_in_tuple(p: *const (u16, [Outer; 2]))
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r);
//@ ens ref_initialized(r);
{
    let _r: &(u16, [Outer; 2]) = &*p; //~should_fail
}

unsafe fn array_with_fraction(p: *const [S; 1])
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r) &*& [1/3](*p |-> ?s);
//@ ens ref_initialized(r) &*& [1/3](*p |-> s);
{
    let _r: &[S; 1] = &*p;
}

unsafe fn array_without_cell(p: *const [Ptr; 1])
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r);
//@ ens ref_initialized(r);
{
    let _r: &[Ptr; 1] = &*p;
}

// The memory is freed between the lemma and the creation of the reference.
unsafe fn freed(p: *mut S, layout: Layout)
//@ req *p |-> ?s &*& is_valid_ref_address(p) == true &*& alloc_block(p as *u8, layout) &*& layout.size() == std::mem::size_of::<S>();
//@ ens true;
{
    //@ let r = precreate_ref(p);
    //@ ref_init_perm_inv();
    //@ ref_origin_min_addr((p as pointer).provenance);
    //@ ref_origin_min_addr((r as pointer).provenance);
    //@ ref_origin_max_addr((p as pointer).provenance);
    //@ ref_origin_max_addr((r as pointer).provenance);
    //@ close_ref_initialized_S(r, 1);
    //@ to_u8s_(p);
    dealloc(p as *mut u8, layout);
    let _r: &S = &*p; //~should_fail
    //@ leak ref_init_perm(_, _) &*& ref_initialized(_);
}

unsafe fn with_fraction(p: *const S)
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r) &*& [1/3](*p |-> ?s);
//@ ens ref_initialized(r) &*& [1/3](*p |-> s);
{
    let _r: &S = &*p;
}

// A struct with a pointer to an UnsafeCell has no UnsafeCell in its own memory.
unsafe fn only_a_pointer(p: *const Ptr)
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r);
//@ ens ref_initialized(r);
{
    let _r: &Ptr = &*p;
}

unsafe fn through_a_reference<'a>(o: &'a Outer)
//@ req [?f]ref_initialized::<Outer>(o) &*& ref_precreated_token::<S>(&(*o).s, ?r) &*& ref_initialized(r);
//@ ens [f]ref_initialized::<Outer>(o) &*& ref_initialized(r);
{
    let _r: &S = &o.s;
}

fn main() {}
