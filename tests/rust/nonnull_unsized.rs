// NonNull::{new_unchecked, as_ptr, as_ref, as_mut} for a `T: ?Sized` pointee (std declares them for `T: ?Sized`).
use std::ptr::NonNull;

struct Inner<T: ?Sized> {
    count: usize,
    data: T,
}

unsafe fn data_ptr<T: ?Sized>(p: NonNull<Inner<T>>) -> *mut T
//@ req pointer_within_limits(&(*p.as_ptr()).data) == true;
//@ ens result == &(*p.as_ptr()).data;
{
    unsafe { &raw mut (*p.as_ptr()).data }
}

unsafe fn data_ptr_no_bounds<T: ?Sized>(p: NonNull<Inner<T>>) -> *mut T
//@ req true;
//@ ens true;
{
    unsafe { &raw mut (*p.as_ptr()).data } //~should_fail
}

unsafe fn wrong_field<T: ?Sized>(p: NonNull<Inner<T>>) -> *mut T
//@ req pointer_within_limits(&(*p.as_ptr()).data) == true;
//@ ens result as *u8 == &(*p.as_ptr()).count as *u8; //~should_fail
{
    unsafe { &raw mut (*p.as_ptr()).data }
}

unsafe fn roundtrip<T: ?Sized>(q: *mut T) -> *mut T
//@ req q as usize != 0;
//@ ens result == q;
{
    unsafe { NonNull::new_unchecked(q).as_ptr() }
}

unsafe fn roundtrip_null<T: ?Sized>(q: *mut T) -> *mut T
//@ req true;
//@ ens true;
{
    unsafe { NonNull::new_unchecked(q).as_ptr() } //~should_fail
}

unsafe fn via_mut<T: ?Sized>(p: &mut NonNull<Inner<T>>) -> *mut Inner<T>
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == v.as_ptr();
{
    let r: &mut Inner<T> = unsafe { p.as_mut() };
    r as *mut Inner<T>
}

// Fat-pointer metadata goes through new_unchecked / as_ptr / as_mut unchanged: neither lost nor invented.
unsafe fn slice_roundtrip(q: *mut [u8]) -> *mut [u8]
//@ req q as *u8 as usize != 0;
//@ ens result.len() == q.len();
{
    unsafe { NonNull::new_unchecked(q).as_ptr() }
}

unsafe fn slice_metadata_lost(q: *mut [u8]) -> *mut [u8]
//@ req q as *u8 as usize != 0 &*& q.len() == 3;
//@ ens result.len() == 0; //~should_fail
{
    unsafe { NonNull::new_unchecked(q).as_ptr() }
}

unsafe fn slice_metadata_invented(q: *mut [u8]) -> *mut [u8]
//@ req q as *u8 as usize != 0;
//@ ens result.len() == q.len() + 1; //~should_fail
{
    unsafe { NonNull::new_unchecked(q).as_ptr() }
}

unsafe fn slice_via_mut(p: &mut NonNull<[u8]>) -> *mut [u8]
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result.len() == v.as_ptr().len();
{
    let r: &mut [u8] = unsafe { p.as_mut() };
    r as *mut [u8]
}

fn main() {}
