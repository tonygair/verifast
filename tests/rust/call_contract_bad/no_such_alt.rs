// verifast_options{ignore_unwind_paths}
// Must fail: the spec file declares no get_unchecked__nosuch.
#![feature(slice_ptr_get)]

unsafe fn get<T>(s: *const [T], i: usize) -> *const T
//@ req i < s.len();
//@ ens true;
{
    unsafe { s.get_unchecked(i) } //~contract_get_unchecked__nosuch
}

fn main() {}
