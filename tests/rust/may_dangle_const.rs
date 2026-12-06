// `#[may_dangle] T` and a constant that depends on T: it can tell `drop` what T is.
#![feature(dropck_eyepatch)]
#![feature(specialization)]
#![allow(incomplete_features)]

pub struct W<'b> { r: &'b u8 }

pub trait Sel { const IS_W: bool; }
impl<T> Sel for T { default const IS_W: bool = false; }
impl<'b> Sel for W<'b> { const IS_W: bool = true; }

pub struct S<T> { x: T }

unsafe impl<#[may_dangle] T> Drop for S<T> {
    fn drop(&mut self) { //~should_fail
        //@ assume(false);
        let _is_w = <T as Sel>::IS_W;
    }
}

fn main() {}
