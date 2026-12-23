// verifast_options{ignore_unwind_paths}

// A second contract of a std function, chosen per call: `//~contract_f__alt` on the line where a call of `f` starts makes that call use
// the contract of `f__alt`, which the spec file declares next to `f`. Without the directive, the call uses `f`'s own contract.

#![feature(slice_ptr_get)]

use std::mem::MaybeUninit;

// get_unchecked__one: one element instead of the whole slice.
unsafe fn get_one<T>(s: *const [T], i: usize) -> *const T
//@ req i < s.len() &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*& [?f](*(s as *T + i) |-> ?v) &*& 0 < f;
//@ ens [f](*(s as *T + i) |-> v) &*& result == s as *T + i;
{
    unsafe { s.get_unchecked(i) } //~contract_get_unchecked__one
}

unsafe fn get_mut_one<T>(s: *mut [T], i: usize) -> *mut T
//@ req i < s.len() &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*& *(s as *T + i) |-> ?v;
//@ ens *(s as *T + i) |-> v &*& result == s as *T + i;
{
    unsafe { s.get_unchecked_mut(i) } //~contract_get_unchecked_mut__one
}

// The same contract without the directive: get_unchecked's own contract asks for the whole slice.
unsafe fn get_one_without<T>(s: *const [T], i: usize) -> *const T
//@ req i < s.len() &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*& [?f](*(s as *T + i) |-> ?v) &*& 0 < f;
//@ ens [f](*(s as *T + i) |-> v) &*& result == s as *T + i;
{
    unsafe { s.get_unchecked(i) } //~should_fail
}

// The default contract still works with the whole slice, on a line without the directive.
unsafe fn get_whole<T>(s: *const [T], i: usize) -> *const T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f &*& i < s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result == s as *T + i;
{
    unsafe { s.get_unchecked(i) }
}

// assume_init_ref__shared: a shared T, not a fixed value. `&*m` is a reborrow of the shared reference that `m` points to.
unsafe fn shared_ref<'a, T>(m: *const MaybeUninit<T>) -> &'a T
//@ req thread_token(?t) &*& [_](<T>.share)(?k, t, m as *T) &*& [?q]lifetime_token(k) &*& [?g]ref_initialized(m);
//@ ens thread_token(t) &*& [q]lifetime_token(k) &*& result == m as *T &*& [g]ref_initialized(result) &*& std::mem::ref_MaybeUninit_token::<T>(m, g);
{
    //@ reborrow_ref_(m);
    unsafe { (&*m).assume_init_ref() } //~contract_assume_init_ref__shared
}

unsafe fn shared_ref_without<'a, T>(m: *const MaybeUninit<T>) -> &'a T
//@ req thread_token(?t) &*& [_](<T>.share)(?k, t, m as *T) &*& [?q]lifetime_token(k) &*& [?g]ref_initialized(m);
//@ ens thread_token(t) &*& [q]lifetime_token(k) &*& result == m as *T &*& [g]ref_initialized(result) &*& std::mem::ref_MaybeUninit_token::<T>(m, g);
{
    //@ reborrow_ref_(m);
    unsafe { (&*m).assume_init_ref() } //~should_fail
}

fn main() {}
