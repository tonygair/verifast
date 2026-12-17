// As reserved_name_method.rs: the name of a module is part of its fns' paths.

#![allow(non_snake_case)]

mod VeriFast_ghost_tail_ { //~should_fail
    pub unsafe fn two(_x: i32) -> i32
    //@ req true;
    //@ ens true;
    {
        2
    }
}

unsafe fn go() -> i32
//@ req true;
//@ ens result == 1;
{
    let r = VeriFast_ghost_tail_::two(1);
    r
}

fn main() {
    unsafe { go(); }
}
