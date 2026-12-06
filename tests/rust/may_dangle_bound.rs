// A bound lets `drop` look inside a T that dangles: with T = &'b u8, `look` reads through the dead 'b.
#![feature(dropck_eyepatch)]

pub trait Look { fn look(&self) -> u8; }

pub struct S<T: Look> { x: T }

unsafe impl<#[may_dangle] T: Look> Drop for S<T> {
    fn drop(&mut self) //~should_fail
    //@ req thread_token(?t) &*& S_full_borrow_content::<T>(t, self)();
    //@ ens thread_token(t);
    {
        //@ assume(false);
        self.x.look();
    }
}

fn main() {}
