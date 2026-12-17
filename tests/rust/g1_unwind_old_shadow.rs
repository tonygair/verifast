// G1: when a panic leaves a req/ens loop or block, its `on_unwind_ens U` is produced with `old_x` meaning the value of
// `x` on entry to the loop. That binding must win over any earlier binding named `old_x`: a ghost local the user calls
// `old_x`, a `?old_x` pattern bound by the loop's own `req`, or the `old_x` of an enclosing req/ens loop that also
// assigns `x`. Otherwise U is produced with the wrong value, possibly `false`, and the path after the panic is dropped.
//
// Each function below can panic, so an `on_unwind_ens false` on the panic's way out must be refused with "Cannot prove
// false" (the should_fail line). With the wrong `old_x` the panic path would be vacuous and the function would verify.

fn may_panic(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == n;
//@ on_unwind_ens thread_token(t);
{
    if n == 7 { panic!(); }
    n
}

// A ghost local named `old_x`, declared after `x`.
fn ghost_named_old()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens false; //~should_fail
{
    let mut x: u64 = 0;
    //@ let old_x = 1;
    loop {
        /*@
        req thread_token(t) &*& x == 0;
        ens thread_token(t);
        on_unwind_ens thread_token(t) &*& old_x == 0;
        @*/
        x = 0;
        may_panic(7);
        break;
    }
}

// A `?old_x` pattern bound by the loop's own `req`.
unsafe fn req_pattern_named_old(p: *mut u64)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens false; //~should_fail
{
    let mut x: u64 = 0;
    let mut i: u64 = 0;
    while i < 1 {
        /*@
        req thread_token(t) &*& *p |-> ?old_x &*& x == 0;
        ens thread_token(t) &*& *p |-> _;
        on_unwind_ens thread_token(t) &*& *p |-> _ &*& old_x == 0;
        @*/
        x = 0;
        may_panic(7);
        i += 1;
    }
}

// Nested req/ens loops that both assign `x`; `x` is first set by an inner req/ens block. Here the panic first leaves the
// outer loop's body, so it is the outer loop's `on_unwind_ens false` that must be refused.
fn nested_old_after_block(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens false;
{
    let mut x: u64 = 0;
    let mut i: u64 = 0;
    while i < n {
        /*@
        req thread_token(t) &*& x == 0;
        ens thread_token(t);
        on_unwind_ens false; //~should_fail
        @*/
        loop {
            /*@
            req thread_token(t);
            ens thread_token(t) &*& x == 1;
            @*/
            x = 1;
            break;
        }
        let mut j: u64 = 0;
        while j < 3 {
            /*@
            req thread_token(t) &*& x == 1;
            ens thread_token(t) &*& x == 1;
            on_unwind_ens thread_token(t) &*& old_x == 1;
            @*/
            x = 1;
            may_panic(7);
            j += 1;
        }
        x = 0;
        i += 1;
    }
}

fn main() {}
