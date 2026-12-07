// VeriFast's type of a closure does not have the lifetimes in its output type. In a fn without lifetime params, such a lifetime can still be
// that of a local variable. So ghost code could choose another one at each call, and stretch a borrow (G357).
#![allow(dead_code)]
use std::marker::PhantomData;

pub struct W<'b> { m: PhantomData<&'b u8> }

/*@
pred<'b> <W<'b>>.own(t, s) = true;

lem W_own_mono<'b0, 'b1>()
    req W_own::<'b0>(?t, ?v) &*& lifetime_inclusion('b1, 'b0) == true;
    ens W_own::<'b1>(t, W::<'b1> { });
{
    open W_own::<'b0>(t, v);
    close W_own::<'b1>(t, W::<'b1> { });
}
@*/

unsafe fn output_known<F: FnOnce() -> X, X>(f: *const F)
//@ req true;
//@ ens true;
{
}

fn never<'b>() -> W<'b> {
    loop {
        //@ inv thread_token(_t);
    }
}

unsafe fn no_lifetime()
//@ req true;
//@ ens true;
{
    let c = || 1u8;
    output_known(&raw const c);
}

unsafe fn local_lifetime()
//@ req true;
//@ ens true;
{
    let c = || never();
    output_known(&raw const c); //~should_fail
}

fn main() {}
