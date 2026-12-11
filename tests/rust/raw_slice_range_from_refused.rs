// See raw_slice_range_to_refused.rs.
#![feature(slice_ptr_get)]

unsafe fn f<T>(s: *mut [T], n: usize) -> *mut [T]
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& 0 <= n &*& n <= s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs;
{
    s.get_unchecked_mut(n..) //~should_fail
}

fn main() {}
