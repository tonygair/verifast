// Ch28 K1, must fail: consts of crate-private traits that the rule leaves without own. Each marked line must be refused.
#![allow(dead_code)]

fn consume<T>(x: T)
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, x);
//@ ens thread_token(t);
{
}

mod m {
    // In one impl the const's type is a struct: not a primitive type, so the rule does not apply, whatever the struct's own is.
    // (A struct whose own is false cannot get a const value by its fields: VeriFast refuses such an initializer.)
    pub struct W { pub x: u32 }
    pub trait A {
        const C: Self;
    }
    impl A for u32 { const C: Self = 0; }
    impl A for W { const C: Self = W { x: 1 }; }

    // char is a primitive type, but its own is not `true` (a Unicode scalar value).
    pub trait B {
        const C: char;
    }
    impl B for u8 { const C: char = 'a'; }

    // A blanket impl: the const's type is a type parameter there, not a primitive type.
    pub trait D {
        const C: Self;
    }
    impl<T: Copy + A> D for (T,) { const C: Self = (T::C,); }
    impl D for u64 { const C: Self = 0; }

    // A const of the trait's type parameter: the rule asks about every impl of the trait, also those that the caller's bound does
    // not select (here E<char> for u16, whose const is a char).
    pub trait E<X> {
        const C: X;
    }
    impl E<u32> for u8 { const C: u32 = 0; }
    impl E<char> for u16 { const C: char = 'b'; }
}

use m::{A, B, D, E};

fn a<T: A>()
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
{
    consume(T::C); //~should_fail
}

fn b<T: B>()
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
{
    consume(T::C); //~should_fail
}

fn d<T: D>()
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
{
    consume(T::C); //~should_fail
}

fn e<T: E<u32>>()
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
{
    consume(T::C); //~should_fail
}

fn main() {}
