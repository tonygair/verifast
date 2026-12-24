// Ch28 K1, must fail: the trait is reachable from outside the crate, so another crate can implement it with a const of a type whose
// own is not true (for example a struct with private fields, whose own is false). Its consts get no own.
#![allow(dead_code)]

fn consume<T>(x: T)
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, x);
//@ ens thread_token(t);
{
}

pub trait Int: Copy {
    const ZERO: Self;
}
impl Int for u16 { const ZERO: Self = 0; }

pub fn zero<T: Int>()
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
{
    consume(T::ZERO); //~should_fail
}

fn main() {}
