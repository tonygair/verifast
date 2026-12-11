// verifast_options{ignore_unwind_paths}
#![feature(slice_ptr_get)]

// Approved by Tony 2026-12-07 23:30 (Ch18). The spec of <*mut [T]>::get_unchecked_mut with `start..end`.

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};

unsafe fn part<T>(s: *mut [T], i: usize, j: usize) -> *mut [T]
//@ req (s as *T)[..s.len()] |-> ?vs &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*& 0 <= i &*& i <= j &*& j <= s.len();
//@ ens (s as *T)[..s.len()] |-> vs &*& result as *T == s as *T + i &*& result.len() == j - i;
{
    unsafe { s.get_unchecked_mut(i..j) }
}

unsafe fn past_the_end<T>(s: *mut [T], j: usize) -> *mut [T]
//@ req (s as *T)[..s.len()] |-> ?vs &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*& 0 <= j &*& j <= s.len() + 1;
//@ ens (s as *T)[..s.len()] |-> vs;
{
    unsafe { s.get_unchecked_mut(0..j) } //~should_fail
}

unsafe fn end_before_start<T>(s: *mut [T], i: usize, j: usize) -> *mut [T]
//@ req (s as *T)[..s.len()] |-> ?vs &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*& 0 <= i &*& i <= s.len() &*& 0 <= j &*& j <= s.len();
//@ ens (s as *T)[..s.len()] |-> vs;
{
    unsafe { s.get_unchecked_mut(i..j) } //~should_fail
}

unsafe fn no_permission<T>(s: *mut [T]) -> *mut [T]
//@ req slice_ptr_valid::<T>(s as *T, s.len()) == true;
//@ ens true;
{
    unsafe { s.get_unchecked_mut(0..0) } //~should_fail
}

unsafe fn half_permission<T>(s: *mut [T]) -> *mut [T]
//@ req [1/2](s as *T)[..s.len()] |-> ?vs &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*& 0 < s.len();
//@ ens [1/2](s as *T)[..s.len()] |-> vs;
{
    unsafe { s.get_unchecked_mut(0..1) } //~should_fail
}

unsafe fn not_valid<T>(s: *mut [T]) -> *mut [T]
//@ req (s as *T)[..s.len()] |-> ?vs &*& 0 <= s.len();
//@ ens (s as *T)[..s.len()] |-> vs;
{
    unsafe { s.get_unchecked_mut(0..0) } //~should_fail
}

// The permission must be for the whole slice, not only for the part that is selected.
unsafe fn part_of_the_slice<T>(s: *mut [T]) -> *mut [T]
//@ req (s as *T)[..s.len() - 1] |-> ?vs &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*& 1 < s.len();
//@ ens (s as *T)[..s.len() - 1] |-> vs;
{
    unsafe { s.get_unchecked_mut(0..1) } //~should_fail
}

// An index of type usize has another spec. See raw_slice_get_unchecked.rs, and raw_slice_range_*_refused.rs for the types that have none.
unsafe fn one_element<T>(s: *mut [T]) -> *mut T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& 0 < s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result == s as *T;
{
    unsafe { s.get_unchecked_mut(0) }
}

unsafe fn after_free()
//@ req true;
//@ ens true;
{
    unsafe {
        let layout = Layout::new::<u8>();
        let p = alloc(layout);
        if p.is_null() { handle_alloc_error(layout) }
        *p = 1;
        //@ close array::<u8>(p + 1, 0, _);
        //@ close array::<u8>(p, 1, _);
        let s = std::ptr::slice_from_raw_parts_mut(p, 1);
        s.get_unchecked_mut(0..1);
        dealloc(p, layout);
        s.get_unchecked_mut(0..1); //~should_fail
    }
}

unsafe fn whole_length<T>(s: *mut [T], j: usize) -> *mut [T]
//@ req (s as *T)[..s.len()] |-> ?vs &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*& 0 <= j &*& j <= s.len();
//@ ens (s as *T)[..s.len()] |-> vs &*& result.len() == s.len(); //~should_fail
{
    unsafe { s.get_unchecked_mut(0..j) }
}

unsafe fn consistent<T>(s: *mut [T], j: usize) -> *mut [T]
//@ req (s as *T)[..s.len()] |-> ?vs &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*& 0 <= j &*& j <= s.len();
//@ ens false; //~should_fail
{
    unsafe { s.get_unchecked_mut(0..j) }
}

fn main() {}
