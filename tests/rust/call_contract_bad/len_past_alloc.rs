// verifast_options{ignore_unwind_paths}
// ATTACK D-1 (must fail): a slice pointer whose length runs past the one element the caller owns. core: "when `self` is not
// dereferenceable is undefined behavior". Rule D asks slice_ptr_valid(p, len), whose pointer_within_limits(p + len) should
// refuse this.
#![feature(slice_ptr_get)]

unsafe fn past(q: *const u32) -> *const u32
//@ req [?f](*q |-> ?v) &*& 0 < f &*& q as usize != 0 &*& q as usize % 4 == 0;
//@ ens [f](*q |-> v);
{
    let s = std::ptr::slice_from_raw_parts(q, 1000);
    unsafe { s.get_unchecked(0) } //~contract_get_unchecked__one
}

fn main() {}
