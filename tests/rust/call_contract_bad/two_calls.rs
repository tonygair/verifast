// verifast_options{ignore_unwind_paths}
// Must fail: two calls of get_unchecked start on the directive's line, so it is not clear which one it means.
#![feature(slice_ptr_get)]

unsafe fn get2<T>(s: *const [T], i: usize) -> (*const T, *const T)
//@ req i < s.len() &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*& [?f](*(s as *T + i) |-> ?v) &*& 0 < f;
//@ ens true;
{
    unsafe { (s.get_unchecked(i), s.get_unchecked(i)) } //~contract_get_unchecked__one
}

fn main() {}
