// verifast_options{ignore_unwind_paths}
// Must fail: with get_unchecked__one, the index must still be in bounds.
#![feature(slice_ptr_get)]

unsafe fn past_the_end<T>(s: *const [T]) -> *const T
//@ req slice_ptr_valid::<T>(s as *T, s.len()) == true &*& [?f](*(s as *T + s.len()) |-> ?v) &*& 0 < f;
//@ ens true;
{
    unsafe { s.get_unchecked(s.len()) } //~contract_get_unchecked__one
}

fn main() {}
