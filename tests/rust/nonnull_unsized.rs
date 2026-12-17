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

unsafe fn via_mut<'a, T: ?Sized>(p: &mut NonNull<Inner<T>>) -> &'a mut Inner<T>
//@ req *p |-> ?v &*& *v.as_ptr() |-> ?x;
//@ ens *p |-> v &*& *(result as *Inner<T>) |-> x &*& ref_mut_end_token(result as *Inner<T>, v.as_ptr());
{
    unsafe { p.as_mut() }
}

unsafe fn via_mut_no_memory<'a, T: ?Sized>(p: &mut NonNull<Inner<T>>) -> &'a mut Inner<T>
//@ req *p |-> ?v;
//@ ens true;
{
    unsafe { p.as_mut() } //~should_fail
}

// Fat-pointer metadata goes through new_unchecked / as_ptr unchanged: neither lost nor invented.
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

unsafe fn slice_via_mut_no_memory<'a>(p: &mut NonNull<[u8]>) -> &'a mut [u8]
//@ req *p |-> ?v;
//@ ens true;
{
    unsafe { p.as_mut() } //~should_fail
}

fn main() {}
