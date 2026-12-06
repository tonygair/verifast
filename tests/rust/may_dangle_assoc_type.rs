// `#[may_dangle] T` and specialization by an associated type: there is no `default fn`, but `<T as Sel>::H` is W<'b> for T = W<'b>, so `drop` can
// use a W<'b> when 'b is over.
#![feature(dropck_eyepatch)]
#![feature(specialization)]
#![allow(incomplete_features)]
use std::marker::PhantomData;

pub struct W<'b> { r: &'b u8 }

pub trait Sel { type H; }
impl<T> Sel for T { default type H = u8; }
impl<'b> Sel for W<'b> { type H = W<'b>; }

pub struct S<T> { m: PhantomData<T>, h: <T as Sel>::H }

unsafe impl<#[may_dangle] T> Drop for S<T> {
    fn drop(&mut self) { //~should_fail
        //@ assume(false);
    }
}

fn main() {}
