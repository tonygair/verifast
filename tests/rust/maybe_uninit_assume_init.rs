// verifast_options{ignore_unwind_paths}

// Specs of MaybeUninit::{as_mut_ptr, assume_init_*}, [T]::get_unchecked_mut and usize::from(u16).

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::mem::MaybeUninit;

unsafe fn read<T>(m: &MaybeUninit<T>) -> T
//@ req [?f](*m |-> ?u) &*& u.inner() == some(?v) &*& [?g]ref_initialized(m);
//@ ens [f](*m |-> u) &*& [g]ref_initialized(m) &*& result == v;
{
    (*m).assume_init_read()
}

unsafe fn read_uninit<T>(m: &MaybeUninit<T>) -> T
//@ req [?f](*m |-> ?u) &*& [?g]ref_initialized(m);
//@ ens [f](*m |-> u) &*& [g]ref_initialized(m);
{
    (*m).assume_init_read() //~should_fail
}

unsafe fn by_ref<T>(m: &MaybeUninit<T>) -> *const T
//@ req [?f](*m |-> ?u) &*& u.inner() == some(?v) &*& [?g]ref_initialized(m);
//@ ens [f](*m |-> u) &*& [g]ref_initialized(m) &*& result == m as *T;
{
    let r = (*m).assume_init_ref() as *const T;
    //@ std::mem::close_ref_initialized_MaybeUninit(m);
    r
}

// The permission for `m` is not there while there is a reference to its contents.
unsafe fn by_ref_not_ended<T>(m: &MaybeUninit<T>) -> *const T
//@ req [?f](*m |-> ?u) &*& u.inner() == some(?v) &*& [?g]ref_initialized(m);
//@ ens [f](*m |-> u) &*& [g]ref_initialized(m) &*& result == m as *T; //~should_fail
{
    (*m).assume_init_ref() as *const T
}

unsafe fn by_ref_uninit<T>(m: &MaybeUninit<T>) -> *const T
//@ req [?f](*m |-> ?u) &*& [_]ref_initialized(m);
//@ ens [f](*m |-> u);
{
    (*m).assume_init_ref() as *const T //~should_fail
}

unsafe fn by_mut<T>(m: &mut MaybeUninit<T>) -> *mut T
//@ req *m |-> ?u &*& u.inner() == some(?v);
//@ ens *m |-> u &*& result == m as *T;
{
    (*m).assume_init_mut() as *mut T
}

// assume_init_mut needs full permission.
unsafe fn by_mut_frac<T>(m: &mut MaybeUninit<T>) -> *mut T
//@ req [1/2](*m |-> ?u) &*& u.inner() == some(?v);
//@ ens [1/2](*m |-> u);
{
    (*m).assume_init_mut() as *mut T //~should_fail
}

unsafe fn write_through_ptr(m: &mut MaybeUninit<u8>)
//@ req *m |-> ?u;
//@ ens *m |-> std::mem::MaybeUninit::new::<u8>(7);
{
    let p = (*m).as_mut_ptr();
    //@ std::mem::open_MaybeUninit(m);
    p.write(7);
    //@ std::mem::close_MaybeUninit(m);
}

// The place's memory could be gone.
unsafe fn ptr_no_place(m: &mut MaybeUninit<u8>)
//@ req true;
//@ ens true;
{
    (*m).as_mut_ptr(); //~should_fail
}

unsafe fn ptr_after_free()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<MaybeUninit<u8>>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    let m = p as *mut MaybeUninit<u8>;
    dealloc(p, layout);
    (&mut *m).as_mut_ptr(); //~should_fail
}

// A part of the permission is enough, also if there is no value. as_mut_ptr gives no more permission than the caller had.
unsafe fn ptr_read_only(m: &mut MaybeUninit<u8>) -> *mut u8
//@ req [1/2](*m |-> ?u);
//@ ens [1/2](*m |-> u) &*& result == m as *u8;
{
    (*m).as_mut_ptr()
}

unsafe fn write_through_ptr_read_only(m: &mut MaybeUninit<u8>)
//@ req [1/2](*m |-> ?u);
//@ ens true;
{
    let p = (*m).as_mut_ptr();
    *p = 7; //~should_fail
}

unsafe fn elem_mut(s: &mut [u8], i: usize) -> *mut u8
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& i < s.len();
//@ ens [f](s as *u8)[..s.len()] |-> vs &*& result == s as *u8 + i;
{
    s.get_unchecked_mut(i) as *mut u8
}

unsafe fn elem_mut_no_elements(s: &mut [u8], i: usize)
//@ req slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& i < s.len();
//@ ens true;
{
    s.get_unchecked_mut(i); //~should_fail
}

unsafe fn elem_mut_address_not_valid(s: &mut [u8], i: usize)
//@ req (s as *u8)[..s.len()] |-> ?vs &*& i < s.len();
//@ ens (s as *u8)[..s.len()] |-> vs;
{
    s.get_unchecked_mut(i); //~should_fail
}

unsafe fn elem_mut_after_free()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    let s = std::ptr::slice_from_raw_parts_mut(p, 1);
    dealloc(p, layout);
    (&mut *s).get_unchecked_mut(0); //~should_fail
}

unsafe fn elem_mut_oob(s: &mut [u8]) -> *mut u8
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens (s as *u8)[..s.len()] |-> vs;
{
    let n = s.len();
    s.get_unchecked_mut(n) as *mut u8 //~should_fail
}

unsafe fn widen(n: u16) -> usize
//@ req true;
//@ ens result == n;
{
    usize::from(n)
}

unsafe fn widen_wrong(n: u16) -> usize
//@ req true;
//@ ens result == 0; //~should_fail
{
    usize::from(n)
}

fn main() {}
