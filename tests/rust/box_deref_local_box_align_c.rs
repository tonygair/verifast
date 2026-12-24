// Must fail: as box_deref_local_box_align.rs, with #[repr(C, align(32))]: field 0 is 32 bytes, and rustc transmutes it to an 8-byte
// *const T (undefined behavior). Lines marked should_fail must be refused.
#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![feature(lang_items)]

use core::marker::PhantomData;
use core::ptr::NonNull;

#[repr(C, align(32))]
pub struct Raw<T: ?Sized> {
    pointer: NonNull<T>,
    _marker: PhantomData<T>,
}

#[lang = "owned_box"]
pub struct Box<T: ?Sized, A = ()>(Raw<T>, A);

unsafe fn read(b: &Box<u8>) -> u8
//@ req *b |-> ?bx &*& [?g](*bx.0.pointer.as_ptr()) |-> ?v;
//@ ens *b |-> bx &*& [g](*bx.0.pointer.as_ptr()) |-> v &*& result == v;
{
    //@ open_points_to(b);
    let r = **b; //~should_fail
    //@ close_points_to(b);
    r
}
