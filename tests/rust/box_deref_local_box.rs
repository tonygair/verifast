// The built-in dereference `*b` of a Box that the crate defines itself, as a copy of alloc does (the lang item owned_box). rustc
// makes it `copy (b.0) as *const T (BoxDerefTransmute)`; VeriFast reads the pointer from the field: `NonNull::as_ptr((b.0).pointer)`
// (vf_mir_translator.ml, the BoxAsNonNull cast whose field 0 is not std::ptr::Unique). So `**b` is a place like `*p` for a raw
// pointer p: reading or writing it needs a points-to chunk for that pointer, and reading the field needs the box's own chunks.
// Lines marked should_fail must be refused.
#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![feature(lang_items)]

use core::marker::PhantomData;
use core::ptr::NonNull;

#[repr(transparent)]
pub struct Raw<T: ?Sized> {
    pointer: NonNull<T>,
    _marker: PhantomData<T>,
}

#[lang = "owned_box"]
pub struct Box<T: ?Sized, A = ()>(Raw<T>, A);

// Positive: a read through the box gives the value at its pointer.
unsafe fn read(b: &Box<u8>) -> u8
//@ req *b |-> ?bx &*& [?g](*bx.0.pointer.as_ptr()) |-> ?v;
//@ ens *b |-> bx &*& [g](*bx.0.pointer.as_ptr()) |-> v &*& result == v;
{
    //@ open_points_to(b);
    let r = **b;
    //@ close_points_to(b);
    r
}

// Positive: a write through the box changes the value at its pointer, and only there.
unsafe fn write(b: &mut Box<u8>, x: &mut u8)
//@ req *b |-> ?bx &*& *bx.0.pointer.as_ptr() |-> _ &*& *x |-> 3;
//@ ens *b |-> bx &*& *bx.0.pointer.as_ptr() |-> 7 &*& *x |-> 3;
{
    //@ open_points_to(b);
    **b = 7;
    //@ close_points_to(b);
}

// Positive: the address of the place is the box's pointer; making it reads nothing of the value.
unsafe fn address(b: &Box<u8>) -> *const u8
//@ req *b |-> ?bx;
//@ ens *b |-> bx &*& result == bx.0.pointer.as_ptr();
{
    //@ open_points_to(b);
    let p = &raw const **b;
    //@ close_points_to(b);
    p
}

// Must fail: a read without a points-to chunk for the box's pointer.
unsafe fn read_without_permission(b: &Box<u8>) -> u8
//@ req *b |-> ?bx;
//@ ens *b |-> bx;
{
    //@ open_points_to(b);
    let r = **b; //~should_fail
    //@ close_points_to(b);
    r
}

// Must fail: the value read is the one at the box's pointer, not another one.
unsafe fn read_value(b: &Box<u8>) -> u8
//@ req *b |-> ?bx &*& [?g](*bx.0.pointer.as_ptr()) |-> ?v;
//@ ens *b |-> bx &*& [g](*bx.0.pointer.as_ptr()) |-> v;
{
    //@ open_points_to(b);
    let r = **b;
    //@ assert r == v + 1; //~should_fail
    //@ close_points_to(b);
    r
}

// Must fail: a write through a box whose value is only shared.
unsafe fn write_shared(b: &mut Box<u8>)
//@ req *b |-> ?bx &*& [1/2](*bx.0.pointer.as_ptr()) |-> _;
//@ ens *b |-> bx &*& [1/2](*bx.0.pointer.as_ptr()) |-> _;
{
    //@ open_points_to(b);
    **b = 7; //~should_fail
    //@ close_points_to(b);
}

// Must fail: the address is the box's pointer, not another one.
unsafe fn address_other(b: &Box<u8>, q: *const u8) -> *const u8
//@ req *b |-> ?bx &*& q != bx.0.pointer.as_ptr();
//@ ens *b |-> bx;
{
    //@ open_points_to(b);
    let p = &raw const **b;
    //@ assert p == q; //~should_fail
    //@ close_points_to(b);
    p
}
