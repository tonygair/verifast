// verifast_options{ignore_unwind_paths}

// The spec of [T]::get_unchecked with a usize. The caller must be able to read the whole slice (G338).

use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};

unsafe fn elem<T>(s: &[T], i: usize) -> *const T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& i < s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result == s as *T + i;
{
    unsafe { s.get_unchecked(i) as *const T }
}

unsafe fn out_of_bounds<T>(s: &[T], i: usize) -> *const T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& i <= s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs;
{
    unsafe { s.get_unchecked(i) as *const T } //~should_fail
}

unsafe fn no_permission<T>(s: &[T], i: usize) -> *const T
//@ req i < s.len();
//@ ens true;
{
    unsafe { s.get_unchecked(i) as *const T } //~should_fail
}

// The permission for the one element isn't enough: `self` is a reference to the whole slice.
unsafe fn one_element<T>(s: &[T], i: usize) -> *const T
//@ req [?f](*(s as *T + i) |-> ?v) &*& 0 < f &*& 0 < i &*& i < s.len();
//@ ens [f](*(s as *T + i) |-> v);
{
    unsafe { s.get_unchecked(i) as *const T } //~should_fail
}

// Accepted before the memory is freed, refused after it.
fn freed()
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
        let m = std::slice::from_raw_parts_mut(p, 1);
        //@ let q = m as *u8;
        //@ open array::<u8>(q, 1, _);
        //@ points_to_limits(q);
        //@ let r = precreate_slice_ref::<u8>(q, 1);
        //@ open slice_ref_init_perm::<u8>(r, q, 1);
        //@ init_ref_readonly::<u8>(r, 1/2);
        //@ points_to_limits(r);
        //@ close slice_ref_initialized::<u8>(r + 1, 0);
        //@ close slice_ref_initialized::<u8>(r, 1);
        let s: &[u8] = &*m;
        //@ close [1/2]array::<u8>(r + 1, 0, _);
        //@ close [1/2]array::<u8>(r, 1, _);
        s.get_unchecked(0);
        //@ open [1/2]array::<u8>(r, 1, _);
        //@ open slice_ref_initialized::<u8>(r, 1);
        //@ end_ref_readonly::<u8>(r);
        //@ close array::<u8>(q, 1, _);
        //@ end_slice_mut::<u8>(q, p, 1);
        dealloc(p, layout);
        s.get_unchecked(0); //~should_fail
    }
}

// The same without the use after the free.
fn not_freed()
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
        let m = std::slice::from_raw_parts_mut(p, 1);
        //@ let q = m as *u8;
        //@ open array::<u8>(q, 1, _);
        //@ points_to_limits(q);
        //@ let r = precreate_slice_ref::<u8>(q, 1);
        //@ open slice_ref_init_perm::<u8>(r, q, 1);
        //@ init_ref_readonly::<u8>(r, 1/2);
        //@ points_to_limits(r);
        //@ close slice_ref_initialized::<u8>(r + 1, 0);
        //@ close slice_ref_initialized::<u8>(r, 1);
        let s: &[u8] = &*m;
        //@ close [1/2]array::<u8>(r + 1, 0, _);
        //@ close [1/2]array::<u8>(r, 1, _);
        s.get_unchecked(0);
        //@ open [1/2]array::<u8>(r, 1, _);
        //@ open slice_ref_initialized::<u8>(r, 1);
        //@ end_ref_readonly::<u8>(r);
        //@ close array::<u8>(q, 1, _);
        //@ end_slice_mut::<u8>(q, p, 1);
        //@ open slice_ref_initialized::<u8>(r + 1, 0);
        //@ open slice_ref_init_perm::<u8>(r + 1, q + 1, 0);
        dealloc(p, layout);
    }
}

unsafe fn another_element<T>(s: &[T], i: usize) -> *const T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& i < s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result == s as *T + i + 1; //~should_fail
{
    unsafe { s.get_unchecked(i) as *const T }
}

unsafe fn consistent<T>(s: &[T], i: usize) -> *const T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& i < s.len();
//@ ens false; //~should_fail
{
    unsafe { s.get_unchecked(i) as *const T }
}

fn main() {}
