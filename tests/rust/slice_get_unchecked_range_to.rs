// verifast_options{ignore_unwind_paths}

// The spec of [T]::get_unchecked with `..end`.

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};

unsafe fn prefix<T>(s: &[T], n: usize) -> *const [T]
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& n <= s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result as *T == s as *T &*& result.len() == n;
{
    unsafe { s.get_unchecked(..n) as *const [T] }
}

unsafe fn prefix_of_empty<T>(s: &[T]) -> *const [T]
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& s.len() == 0;
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result.len() == 0;
{
    unsafe { s.get_unchecked(..0) as *const [T] }
}

unsafe fn past_the_end<T>(s: &[T], n: usize) -> *const [T]
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& n <= s.len() + 1;
//@ ens [f](s as *T)[..s.len()] |-> vs;
{
    unsafe { s.get_unchecked(..n) as *const [T] } //~should_fail
}

unsafe fn no_permission<T>(s: &[T]) -> *const [T]
//@ req true;
//@ ens true;
{
    unsafe { s.get_unchecked(..0) as *const [T] } //~should_fail
}

// The permission must be for the whole slice, not only for the part that is selected.
unsafe fn part_of_the_slice<T>(s: &[T]) -> *const [T]
//@ req [?f](s as *T)[..1] |-> ?vs &*& 0 < f &*& 1 < s.len();
//@ ens [f](s as *T)[..1] |-> vs;
{
    unsafe { s.get_unchecked(..1) as *const [T] } //~should_fail
}

// The fraction of a chunk is positive (G286), so nobody can call this, and the spec's own `0 < f` holds here. `fraction_zero` tries to.
unsafe fn fraction_not_positive<T>(s: &[T], n: usize) -> *const [T]
//@ req exists::<real>(?f) &*& f <= 0 &*& [f]array::<T>(s as *T, s.len(), ?vs) &*& n <= s.len();
//@ ens [f]array::<T>(s as *T, s.len(), vs);
{
    unsafe { s.get_unchecked(..n) as *const [T] }
}

unsafe fn fraction_zero<T>(s: &[T], n: usize) -> *const [T]
//@ req array::<T>(s as *T, s.len(), ?vs) &*& n <= s.len();
//@ ens array::<T>(s as *T, s.len(), vs);
{
    //@ close exists::<real>(0);
    unsafe { fraction_not_positive(s, n) } //~should_fail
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
        s.get_unchecked(..1);
        //@ open [1/2]array::<u8>(r, 1, _);
        //@ open slice_ref_initialized::<u8>(r, 1);
        //@ end_ref_readonly::<u8>(r);
        //@ close array::<u8>(q, 1, _);
        //@ end_slice_mut::<u8>(q, p, 1);
        dealloc(p, layout);
        s.get_unchecked(..1); //~should_fail
    }
}

unsafe fn one_more<T>(s: &[T], n: usize) -> *const [T]
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& n <= s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result.len() == n + 1; //~should_fail
{
    unsafe { s.get_unchecked(..n) as *const [T] }
}

unsafe fn consistent<T>(s: &[T], n: usize) -> *const [T]
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& n <= s.len();
//@ ens false; //~should_fail
{
    unsafe { s.get_unchecked(..n) as *const [T] }
}

fn main() {}
