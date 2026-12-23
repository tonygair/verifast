// verifast_options{ignore_unwind_paths}
// Must fail: the directive names get_unchecked__one, but no call of get_unchecked starts on its line.
#![feature(slice_ptr_get)]

unsafe fn get<T>(s: *const [T], i: usize) -> *const T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& i < s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result == s as *T + i;
{
    let n = i; //~contract_get_unchecked__one
    unsafe { s.get_unchecked(n) }
}

fn main() {}
