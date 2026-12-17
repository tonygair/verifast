// SOUNDNESS (G372). An unsizing coercion adds a length or a vtable to a pointer. Only for an array of known length to a slice does VeriFast know which. It took the
// others for plain casts, so that two results had the same length, whatever they were made from. For dyn, see unsizing_to_dyn.rs.
#![feature(unsize, coerce_unsized)]
#![allow(dead_code)]
use std::cell::Cell;
use std::marker::Unsize;
use std::ops::CoerceUnsized;
use std::ptr::NonNull;

pub struct Inner<T: ?Sized> { count: u8, value: T }
pub struct Ptr<T: ?Sized> { p: *const T }
impl<T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<Ptr<U>> for Ptr<T> {}

// A safe fn
pub fn in_struct(a: *const Inner<[u16; 4]>, b: *const Inner<[u16; 5]>) {
    let a1 = a as *const Inner<[u16]>; //~should_fail
    let b1 = b as *const Inner<[u16]>;
    let la = (a1 as *const [u16]).len();
    let lb = (b1 as *const [u16]).len();
    unsafe { std::hint::assert_unchecked(la == lb) };
}

unsafe fn generic<T: Unsize<U>, U: ?Sized>(a: *const Inner<T>) -> *const Inner<U>
//@ req true;
//@ ens true;
{
    a //~should_fail
}

unsafe fn const_parameter<const N: usize>(a: *const [u8; N]) -> *const [u8]
//@ req true;
//@ ens true;
{
    a //~should_fail
}

unsafe fn const_parameter_ref<'a, const N: usize>(a: &'a [u8; N]) -> &'a [u8]
//@ req true;
//@ ens true;
{
    a //~should_fail
}

unsafe fn in_cell(a: *const Cell<[u8; 2]>) -> *const Cell<[u8]>
//@ req true;
//@ ens true;
{
    a //~should_fail
}

unsafe fn in_nonnull(a: NonNull<[u8; 2]>) -> NonNull<[u8]>
//@ req true;
//@ ens true;
{
    a //~should_fail
}

unsafe fn in_box(a: Box<[u8; 2]>) -> Box<[u8]>
//@ req true;
//@ ens true;
{
    a //~should_fail
}

unsafe fn in_own_pointer(a: Ptr<[u8; 2]>) -> Ptr<[u8]>
//@ req true;
//@ ens true;
{
    a //~should_fail
}

// The length is known. Other coercions of pointers are not affected.

const LEN: usize = 3;

unsafe fn literal_ok(a: *const [u16; 4]) -> usize
//@ req true;
//@ ens result == 4;
{
    let s: *const [u16] = a;
    s.len()
}

unsafe fn evaluated_ok(a: *const [u16; LEN], b: *const [u16; 2 * LEN + 1]) -> usize
//@ req true;
//@ ens result == 3;
{
    let s: *const [u16] = a;
    let t: *const [u16] = b;
    let n = t.len();
    //@ assert n == 7;
    s.len()
}

unsafe fn mut_to_const_ok(a: *mut u8) -> *const u8
//@ req true;
//@ ens result == a;
{
    a
}

unsafe fn array_to_element_ok(a: *const [u8; 4]) -> *const u8
//@ req true;
//@ ens result == a as *u8;
{
    a as *const u8
}

fn main() {}
