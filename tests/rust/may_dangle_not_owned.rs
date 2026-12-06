// S<T> has only a raw pointer to T, so rustc does not check that a T can still be dropped when an S<T> is. But `drop` drops a T, and T's
// destructor can read through a lifetime that is over.
#![feature(dropck_eyepatch)]

pub struct S<T> { p: *mut T }

unsafe impl<#[may_dangle] T> Drop for S<T> {
    fn drop(&mut self) //~should_fail
    //@ req thread_token(?t) &*& S_full_borrow_content::<T>(t, self)();
    //@ ens thread_token(t);
    {
        //@ assume(false);
        unsafe { std::ptr::drop_in_place(self.p); }
    }
}

fn main() {}
