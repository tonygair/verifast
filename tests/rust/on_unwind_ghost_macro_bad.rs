// The steps of an `on_unwind` in a macro expanded twice are checked in each expansion: here they cannot give the unwind
// postcondition, so VeriFast must refuse (run with a check of the reason: "No matching heap chunks" for Tok, at the
// unwind postcondition, line 28).

#![allow(dead_code)]

/*@

pred Tok() = true;

@*/

unsafe fn may_panic_plain()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
}

pub struct A(u8);
pub struct B(u8);

macro_rules! methods {
    () => {
        unsafe fn tail(&self)
        //@ req true;
        //@ ens true;
        //@ on_unwind_ens Tok();
        {
            may_panic_plain() /*@ on_unwind { assert true; } @*/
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
