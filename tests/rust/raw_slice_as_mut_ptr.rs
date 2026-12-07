// <*mut [T]>::as_mut_ptr (G282): the cast `self as *mut T`. It reads nothing and gives no access.
#![feature(slice_ptr_get)]

// The same address and provenance; nothing needs to be owned
unsafe fn same_pointer<T>(p: *mut [T]) -> *mut T
//@ req true;
//@ ens result == p as *T &*& result as usize == p as *T as usize &*& (result as pointer).provenance == (p as *T as pointer).provenance;
//@ on_unwind_ens false;
{
    p.as_mut_ptr()
}

unsafe fn set_first(p: *mut [u8])
//@ req (p as *u8)[..p.len()] |-> ?vs &*& 0 < p.len();
//@ ens array::<u8>(p as *u8, p.len(), _);
{
    let q = p.as_mut_ptr();
    //@ open array(q, _, _);
    *q = 1;
    //@ close array(q, p.len(), _);
}

unsafe fn no_write(p: *mut [u8])
//@ req 0 < p.len();
//@ ens true;
{
    let q = p.as_mut_ptr();
    *q = 1; //~should_fail
}

unsafe fn no_read(p: *mut [u8]) -> u8
//@ req 0 < p.len();
//@ ens true;
{
    let q = p.as_mut_ptr();
    *q //~should_fail
}

unsafe fn other_provenance(p: *mut [u8], q: *mut u8) -> *mut u8
//@ req q as usize == p as *u8 as usize;
//@ ens result == q; //~should_fail
{
    p.as_mut_ptr()
}

unsafe fn not_the_second(p: *mut [u8]) -> *mut u8
//@ req true;
//@ ens result == p as *u8 + 1; //~should_fail
{
    p.as_mut_ptr()
}

unsafe fn not_nonnull(p: *mut [u8]) -> *mut u8
//@ req true;
//@ ens result as usize != 0; //~should_fail
{
    p.as_mut_ptr()
}

unsafe fn consistent(p: *mut [u8]) -> *mut u8
//@ req true;
//@ ens false; //~should_fail
{
    p.as_mut_ptr()
}

fn main() {}
