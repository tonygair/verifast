// See raw_slice_range_to_refused.rs. `get_unchecked`, the twin for `*const [T]`, is for a usize only.
#![feature(slice_ptr_get)]

unsafe fn f<T>(s: *const [T], i: usize, j: usize) -> *const [T]
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& 0 <= i &*& i <= j &*& j <= s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs;
{
    s.get_unchecked(i..j) //~should_fail
}

fn main() {}
