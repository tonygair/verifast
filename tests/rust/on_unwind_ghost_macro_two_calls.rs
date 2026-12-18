// Counting calls per body must still refuse an `on_unwind` where, in one body, more than one call ends at that point (a `?`
// after a call), also when the macro is expanded twice. (Run with a check of the reason.)

#![allow(dead_code)]

unsafe fn may_fail() -> Option<u8>
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    None
}

pub struct A(u8);
pub struct B(u8);

macro_rules! methods {
    () => {
        unsafe fn tried(&self) -> Option<u8>
        //@ req true;
        //@ ens true;
        //@ on_unwind_ens true;
        {
            let x = may_fail()? /*@ on_unwind { assert true; } @*/;
            Some(x)
        }
    };
}

impl A {
    methods!();
}

impl B {
    methods!();
}

fn main() {}
