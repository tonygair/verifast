// A trait-level lifetime parameter that occurs in a parameter type is not resolved from the argument's lifetime:
// at a call through `T: Tr<'b>`, the argument `w: W<'x>` (with `'x: 'b`) would give `'x`, not the real trait
// argument `'b`. It stays 'static, so the caller's `'x` token does not meet the callee's `'a` token requirement.

pub struct W<'a> { r: &'a u8 }

pub unsafe trait Tr<'a> {
    unsafe fn f(w: W<'a>) -> u8;
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a);
}

pub unsafe fn caller<'b, 'x: 'b, T: Tr<'b>>(w: W<'x>) -> u8
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('x);
//@ ens thread_token(t) &*& [q]lifetime_token('x);
{
    T::f(w) //~should_fail
}

fn main() {}
