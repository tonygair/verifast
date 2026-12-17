// T has no bounds, but specialization still lets `drop` look inside a T: `helper` calls `Look::look`, which runs the impl for W<'b> if T is
// W<'b>. That impl reads through 'b, which can be over.
#![feature(dropck_eyepatch)]
#![feature(specialization)]
#![allow(incomplete_features)]

pub struct W<'b>(&'b u8);

trait Look { fn look(&self) -> u8; }
impl<T> Look for T { default fn look(&self) -> u8 { 0 } }
impl<'b> Look for W<'b> { fn look(&self) -> u8 { *self.0 } }

fn helper<T>(x: &T) -> u8 { x.look() }

pub struct S<T> { x: T }

unsafe impl<#[may_dangle] T> Drop for S<T> {
    fn drop(&mut self) //~should_fail
    //@ req thread_token(?t) &*& S_full_borrow_content::<T>(t, self)();
    //@ ens thread_token(t);
    {
        //@ assume(false);
        helper(&self.x);
    }
}

fn main() {}
