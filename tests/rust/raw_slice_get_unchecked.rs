// verifast_options{ignore_unwind_paths}

// The spec of <*const [T]>::get_unchecked and <*mut [T]>::get_unchecked_mut, for a usize index.

#![feature(slice_ptr_get)]

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};

unsafe fn get<T>(s: *const [T], i: usize) -> *const T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& i < s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result == s as *T + i;
{
    unsafe { s.get_unchecked(i) }
}

unsafe fn get_mut<T>(s: *mut [T], i: usize) -> *mut T
//@ req (s as *T)[..s.len()] |-> ?vs &*& i < s.len();
//@ ens (s as *T)[..s.len()] |-> vs &*& result == s as *T + i;
{
    unsafe { s.get_unchecked_mut(i) }
}

unsafe fn set_first(s: *mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& 0 < s.len();
//@ ens array::<u8>(s as *u8, s.len(), _);
{
    unsafe {
        let p = s.get_unchecked_mut(0);
        //@ open array(p, _, _);
        *p = 1;
        //@ close array(p, s.len(), _);
    }
}

unsafe fn past_the_end<T>(s: *const [T]) -> *const T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f;
//@ ens [f](s as *T)[..s.len()] |-> vs;
{
    unsafe { s.get_unchecked(s.len()) } //~should_fail
}

unsafe fn past_the_end_mut<T>(s: *mut [T]) -> *mut T
//@ req (s as *T)[..s.len()] |-> ?vs;
//@ ens (s as *T)[..s.len()] |-> vs;
{
    unsafe { s.get_unchecked_mut(s.len()) } //~should_fail
}

// An empty slice has no element.
unsafe fn of_empty<T>(s: *const [T]) -> *const T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& s.len() == 0;
//@ ens [f](s as *T)[..s.len()] |-> vs;
{
    unsafe { s.get_unchecked(0) } //~should_fail
}

unsafe fn no_permission<T>(s: *const [T]) -> *const T
//@ req 0 < s.len();
//@ ens true;
{
    unsafe { s.get_unchecked(0) } //~should_fail
}

// The permission must be for the whole slice.
unsafe fn part_of_the_slice<T>(s: *const [T]) -> *const T
//@ req [?f](s as *T)[..1] |-> ?vs &*& 0 < f &*& 1 < s.len();
//@ ens [f](s as *T)[..1] |-> vs;
{
    unsafe { s.get_unchecked(0) } //~should_fail
}

// The fraction of a chunk is positive (G286), so nobody can call this, and the spec's own `0 < f` holds here. `fraction_zero` tries to.
unsafe fn fraction_not_positive<T>(s: *const [T], i: usize) -> *const T
//@ req exists::<real>(?f) &*& f <= 0 &*& [f]array::<T>(s as *T, s.len(), ?vs) &*& i < s.len();
//@ ens [f]array::<T>(s as *T, s.len(), vs);
{
    unsafe { s.get_unchecked(i) }
}

unsafe fn fraction_zero<T>(s: *const [T], i: usize) -> *const T
//@ req array::<T>(s as *T, s.len(), ?vs) &*& i < s.len();
//@ ens array::<T>(s as *T, s.len(), vs);
{
    //@ close exists::<real>(0);
    unsafe { fraction_not_positive(s, i) } //~should_fail
}

unsafe fn after_free()
//@ req true;
//@ ens true;
{
    unsafe {
        let layout = Layout::new::<u8>();
        let p = alloc(layout);
        if p.is_null() { handle_alloc_error(layout) }
        let s = std::ptr::slice_from_raw_parts_mut(p, 1);
        dealloc(p, layout);
        s.get_unchecked_mut(0); //~should_fail
    }
}

unsafe fn read_only_gives_no_write(s: *mut [u8])
//@ req [1/2](s as *u8)[..s.len()] |-> ?vs &*& 0 < s.len();
//@ ens [1/2]array::<u8>(s as *u8, s.len(), _);
{
    unsafe {
        let p = s.get_unchecked_mut(0);
        //@ open [1/2]array(p, _, _);
        *p = 1; //~should_fail
    }
}

unsafe fn not_the_next<T>(s: *const [T], i: usize) -> *const T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& i < s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result == s as *T + i + 1; //~should_fail
{
    unsafe { s.get_unchecked(i) }
}

unsafe fn consistent<T>(s: *const [T], i: usize) -> *const T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& i < s.len();
//@ ens false; //~should_fail
{
    unsafe { s.get_unchecked(i) }
}

fn main() {}
