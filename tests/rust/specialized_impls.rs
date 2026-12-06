// Several impls of one trait for a type parameter (specialization). rustc gives the fns of all of them the same path,
// `<T as Tr>::f`. Each is verified against its own spec.

#![feature(specialization)]
#![allow(dead_code)]
#![allow(incomplete_features)]

trait Special {}
trait VerySpecial: Special {}

trait Tr {
    fn f(x: u8) -> u8;
}

impl<T> Tr for T {
    default fn f(_x: u8) -> u8
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& result == 1;
    {
        1
    }
}

impl<T: Special> Tr for T {
    default fn f(_x: u8) -> u8
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& result == 2;
    {
        2
    }
}

impl<T: VerySpecial> Tr for T {
    fn f(_x: u8) -> u8
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& result == 3; //~should_fail
    {
        4
    }
}

fn main() {}
