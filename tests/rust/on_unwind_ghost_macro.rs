// `f(..) /*@ on_unwind { S } @*/` inside a macro that is expanded more than once. Each expansion is a body of its own, with
// its own call at the same place in the source; the on_unwind belongs to that call in each body, and S is checked on each
// body's unwind path. (Before this, the calls of all bodies were counted together, and two expansions were refused as
// "more than one call ends at this point".) Run with unwind paths checked. The failing cases are in
// on_unwind_ghost_macro_bad.rs and on_unwind_ghost_macro_two_calls.rs.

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
        // Tail call.
        unsafe fn tail(&self)
        //@ req true;
        //@ ens true;
        //@ on_unwind_ens Tok();
        {
            may_panic_plain() /*@ on_unwind { close Tok(); } @*/
        }

        // Statement.
        unsafe fn stmt(&self)
        //@ req true;
        //@ ens Tok();
        //@ on_unwind_ens Tok();
        {
            may_panic_plain() /*@ on_unwind { close Tok(); } @*/;
            //@ close Tok();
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
