// Must fail: field 0 of this crate's Box has the one non-PhantomData field `pointer: NonNull<T>`, but #[repr(align(16))] makes it 16
// bytes, so rustc's transmute of field 0 to an 8-byte *const T is undefined behavior. The built-in dereference is read from the
// field only for a field 0 without align(N) (vf_mir_translator.ml, the BoxAsNonNull cast). See also box_deref_local_box_align_c.rs.
// Lines marked should_fail must be refused.
#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![feature(lang_items)]

use core::marker::PhantomData;
use core::ptr::NonNull;

#[repr(align(16))]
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
