// A closure that captures nothing is verified, and can be passed, also if the item that it is in has lifetime parameters: those of an impl, or
// early-bound ones of a fn (G200). (With late-bound ones, as in closure_args.rs, rustc's type of the closure does not mention them.)
// VeriFast's type of the closure leaves these lifetimes out. So nothing that VeriFast knows about that type may depend on them.
//
// A closure whose arguments or output mention a lifetime is verified, but its contract gives its body a token for that lifetime
// that no caller of `pass` (code of this crate) provides (closure_dead_lifetime/full_chain.rs). Those calls below are refused. It
// may be passed to a std function whose generic arguments name no type of this crate, while the caller holds the lifetimes in
// them (`method`'s fold, closure_dead_lifetime/held_lifetimes.rs).

#![allow(dead_code)]

unsafe fn pass<F>(f: F)
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t);
{
}

struct A<'a> { r: &'a u8 }

impl<'a> A<'a> {
    unsafe fn method<'b>(it: std::slice::Iter<'b, u8>) -> u64
    //@ req thread_token(?t) &*& [?q]lifetime_token('b) &*& <std::slice::Iter<'b, u8>>.own(t, it);
    //@ ens thread_token(t) &*& [q]lifetime_token('b);
    {
        //@ close_closure_own::<{closure 0}>(t);
        //@ close u64_own(t, 0);
        it.fold/*@::<'b, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc, _x| if acc < 1000 { acc + 1 } else { acc })
    }

    // A closure without lifetimes in its signature, in an impl with a lifetime parameter, can be passed.
    unsafe fn no_lifetime_in_sig()
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        //@ close_closure_own::<{closure 0}>(t);
        pass(|x: u8| x / 2)
    }

    // The impl's lifetime occurs in the closure's parameter.
    unsafe fn in_param()
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        //@ close_closure_own::<{closure 0}>(t);
        pass(|_x: &'a u8| 1u8) //~should_fail
    }

    // The closure's body is verified.
    unsafe fn overflow()
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        //@ close_closure_own::<{closure 0}>(t);
        pass(|x: u8| x + 1) //~should_fail
    }

    unsafe fn bad_write()
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        //@ close_closure_own::<{closure 0}>(t);
        pass(|| { unsafe { *(8 as *mut u8) = 1; } }) //~should_fail
    }

    // It is verified for all lifetimes.
    unsafe fn longer()
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        //@ close_closure_own::<{closure 0}>(t);
        pass( //~should_fail
            |x: &'a u8| -> &'static u8 { unsafe { &*(x as *const u8) } }) //~should_fail
    }

    unsafe fn capture(n: u8)
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        pass(move || n) //~should_fail
    }

    unsafe fn type_param<T>()
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        pass(|| 1u8) //~should_fail
    }

    unsafe fn const_param<const N: usize>()
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        pass(|| 1u8) //~should_fail
    }
}

// Early-bound lifetime parameters of a fn
unsafe fn early<'a: 'b, 'b>()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    //@ close_closure_own::<{closure 0}>(t);
    pass(|_x: &'a u8, _y: &'b u8| 1u8) //~should_fail
}

unsafe fn early_no_lifetime_in_sig<'a: 'b, 'b>()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    //@ close_closure_own::<{closure 0}>(t);
    pass(|x: u8| x / 2)
}

// A trait impl, and a closure inside a closure
trait Tr {
    unsafe fn go();
    //@ req thread_token(?t);
    //@ ens thread_token(t);

    // Here, Self is a type parameter.
    unsafe fn default_body()
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        pass(|| 1u8) //~should_fail
    }
}

impl<'a> Tr for A<'a> {
    unsafe fn go()
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        //@ close_closure_own::<{closure 0}>(t);
        pass(|| { let _inner = |x: u8| x; })
    }
}

impl<'a> A<'a> {
    unsafe fn inner_is_verified()
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        //@ close_closure_own::<{closure 0}>(t);
        pass(|| { let _inner = |x: u8| x + 1; }) //~should_fail
    }
}

// The closure does not get the where-clauses of the items that it is in. (It is verified for lifetimes that need not be theirs.) The names here
// are those that VeriFast gives to the lifetimes in a closure's signature.
struct B<'_closure1, '_closure2> { r: &'_closure1 u8, s: &'_closure2 u8 }

impl<'_closure1: '_closure2, '_closure2: '_closure1> B<'_closure1, '_closure2> {
    unsafe fn names()
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        //@ close_closure_own::<{closure 0}>(t);
        pass( //~should_fail
            |x: &'_closure1 u8| -> &'_closure2 u8 { x }) //~should_fail
    }
}

fn main() {}
