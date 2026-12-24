// From the attack on the implied type-parameter bounds (change A vs G255). A safe fn that a `drop` with `#[may_dangle] T` can reach is meant to be verified WITHOUT
// assuming that T's lifetimes are alive. Change A gives its body `lifetime_inclusion('a, lft_of_type::<T>())` from its
// `&'a W<T>` parameter, and with the [q]lifetime_token('a) of the generated contract that yields a token for T's
// lifetimes. Each `//~should_fail` line must be refused; if VeriFast accepts it, the G255 protection is bypassed.
#![feature(dropck_eyepatch)]

pub struct W<V> { v: V }

fn helper<'a, T>(x: &'a W<T>) {
    //@ assert [?q]lifetime_token('a);
    //@ let q1 = lifetime_token_trade('a, q, lft_of_type::<T>()); //~should_fail
    //@ assume(false);
}

pub struct S<T> { x: W<T> }

unsafe impl<#[may_dangle] T> Drop for S<T> {
    fn drop(&mut self)
    {
        //@ assume(false);
        helper(&self.x);
    }
}

fn main() {}
