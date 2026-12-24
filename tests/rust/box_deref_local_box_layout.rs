// The built-in dereference `*b` of a Box that the crate defines itself is read as `NonNull::as_ptr((b.0).pointer)` only when field 0
// is exactly that pointer: a struct of this crate whose only field that is not a PhantomData is `pointer: NonNull<_>`
// (vf_mir_translator.ml, the BoxAsNonNull cast). rustc does not check this: for the struct below it transmutes the whole field 0
// (two pointers) to one pointer, which is undefined behavior. So VeriFast must refuse `**b` here. Lines marked should_fail must be
// refused.
#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![feature(lang_items)]

use core::marker::PhantomData;
use core::ptr::NonNull;

pub struct Raw<T: ?Sized> {
    first: NonNull<T>,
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
