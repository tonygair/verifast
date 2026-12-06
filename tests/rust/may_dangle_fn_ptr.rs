// T has no bounds, and S owns a T. But S also holds a function that can look inside a T: with T = &'b u8 and `f` a fn that reads it, `drop`
// reads through 'b, which can be over.
#![feature(dropck_eyepatch)]

pub struct Inner<T> { f: fn(&T) -> u8 }
pub struct S<T> { x: T, i: Inner<T> }

unsafe impl<#[may_dangle] T> Drop for S<T> {
    fn drop(&mut self) //~should_fail
    //@ req thread_token(?t) &*& S_full_borrow_content::<T>(t, self)();
    //@ ens thread_token(t);
    {
        //@ assume(false);
        (self.i.f)(&self.x);
    }
}

fn main() {}
