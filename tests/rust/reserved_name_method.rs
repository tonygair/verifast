// G226: VeriFast takes a call of a method with this name for the tag of a ghost command after a tail expression. (Without the
// check, there is an uncaught exception here, since there is no such ghost command.)

#![allow(non_snake_case)]

#[derive(Clone, Copy)]
struct S { x: i32 }

impl S {
    unsafe fn VeriFast_ghost_tail_7(self) -> S //~should_fail
    //@ req true;
    //@ ens true;
    {
        S { x: 2 }
    }
}

unsafe fn go() -> i32
//@ req true;
//@ ens result == 1;
{
    let s = S { x: 1 }.VeriFast_ghost_tail_7();
    s.x
}

fn main() {
    unsafe { go(); }
}
