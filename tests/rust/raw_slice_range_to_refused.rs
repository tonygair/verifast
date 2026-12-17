// get_unchecked_mut on a raw slice is for a usize and for `start..end` only. One file for each refused index type: VeriFast stops at this error.
#![feature(slice_ptr_get)]

unsafe fn f<T>(s: *mut [T], n: usize) -> *mut [T]
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& 0 <= n &*& n <= s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs;
{
    s.get_unchecked_mut(..n) //~should_fail
}

fn main() {}
