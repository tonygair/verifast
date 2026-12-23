// verifast_options{ignore_unwind_paths}
// Must fail: with get_unchecked__one, the element at the index is still needed (here the caller has a different one).
#![feature(slice_ptr_get)]

unsafe fn other_element<T>(s: *const [T], i: usize) -> *const T
//@ req 0 < i &*& i < s.len() &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*& [?f](*(s as *T) |-> ?v) &*& 0 < f;
//@ ens true;
{
    unsafe { s.get_unchecked(i) } //~contract_get_unchecked__one
}

fn main() {}
