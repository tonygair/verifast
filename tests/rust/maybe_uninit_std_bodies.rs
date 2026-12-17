// verifast_options{ignore_unwind_paths}

// Evidence for trusted specs in std/lib.rsspec (G93): the bodies that std gives these functions (verify-rust-std 5963c85a), as free
// functions with the same specs (but see assume_init_read). They use only specs that were there before. `intrinsics::assert_inhabited` is left out: it panics if T
// has no values, and then the precondition is false.

use std::mem::MaybeUninit;
//@ use std::mem::MaybeUninit;

unsafe fn as_mut_ptr<'a, T>(self_: &'a mut MaybeUninit<T>) -> *mut T
//@ req [?f](*self_ |-> ?m);
//@ ens [f](*self_ |-> m) &*& result == self_ as *T;
{
    self_ as *mut MaybeUninit<T> as *mut T
}

// The trusted spec says slightly more: any fraction will do, and the MaybeUninit value (not just the T in it) stays the same.
// `open_MaybeUninit` needs the full permission and forgets that value.
unsafe fn assume_init_read<'a, T>(self_: &'a MaybeUninit<T>) -> T
//@ req *self_ |-> ?m &*& m.inner() == some(?v);
//@ ens *self_ |-> ?m1 &*& m1.inner() == some(v) &*& result == v;
{
    //@ std::mem::open_MaybeUninit(self_);
    (self_ as *const MaybeUninit<T> as *const T).read()
    //@ std::mem::close_MaybeUninit(self_);
}

unsafe fn assume_init_mut<'a, T>(self_: &'a mut MaybeUninit<T>) -> &'a mut T
//@ req *self_ |-> ?m &*& m.inner() == some(?v);
//@ ens *self_ |-> m &*& result == self_ as *T;
{
    &mut *(self_ as *mut MaybeUninit<T> as *mut T)
}

unsafe fn usize_from_u16(small: u16) -> usize
//@ req true;
//@ ens result == small;
{
    small as usize
}

fn main() {}
