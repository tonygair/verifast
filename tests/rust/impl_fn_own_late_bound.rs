// A call of a trait fn that is routed to a local impl's fn passes 'erased for each late-bound lifetime param of the impl
// fn, as a direct call does. The impl fn can have late-bound params that the trait fn has not: in
// `impl Add<&str> for S`, `fn add(self, other: &str)` has its own (`other`'s lifetime is not the impl's). Before, the
// call passed the trait fn's count instead, and failed with "Incorrect number of type arguments".

use std::ops::Add;

struct S {
    n: usize,
}

impl Add<&str> for S {
    type Output = S;

    fn add(self, other: &str) -> S
    //@ req thread_token(?t) &*& <S>.own(t, self);
    //@ ens thread_token(t) &*& <S>.own(t, result) &*& result.n == 7;
    {
        //@ open <S>.own(t, self);
        let r = S { n: 7 };
        //@ close <S>.own(t, r);
        r
    }
}

// The impl fn's contract is the one used: result.n == 7.
fn use_add(s: S, x: &str) -> S
//@ req thread_token(?t) &*& <S>.own(t, s);
//@ ens thread_token(t) &*& <S>.own(t, result) &*& result.n == 7;
{
    s + x
}

fn use_add_literal(s: S) -> S
//@ req thread_token(?t) &*& <S>.own(t, s);
//@ ens thread_token(t) &*& <S>.own(t, result) &*& result.n == 7;
{
    s + "x"
}

// Refused: the contract says 7, not 8.
fn use_add_wrong(s: S, x: &str) -> S
//@ req thread_token(?t) &*& <S>.own(t, s);
//@ ens thread_token(t) &*& <S>.own(t, result) &*& result.n == 8; //~should_fail
{
    s + x
}

// An impl fn with no late-bound param of its own still works (the lifetime is the impl's).
struct T {
    n: usize,
}

impl<'a> Add<&'a str> for T {
    type Output = T;

    fn add(self, other: &'a str) -> T
    //@ req thread_token(?t) &*& <T>.own(t, self);
    //@ ens thread_token(t) &*& <T>.own(t, result) &*& result.n == 3;
    {
        //@ open <T>.own(t, self);
        let r = T { n: 3 };
        //@ close <T>.own(t, r);
        r
    }
}

fn use_add_named(s: T, x: &str) -> T
//@ req thread_token(?t) &*& <T>.own(t, s);
//@ ens thread_token(t) &*& <T>.own(t, result) &*& result.n == 3;
{
    s + x
}

fn main() {}
