// G1, Approved 2026-12-17 (prototype). What `on_unwind_ens U;` on a loop or block specification does not allow. Run without
// -ignore_unwind_paths (the paths after a panic checked).

fn may_panic(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == n;
//@ on_unwind_ens thread_token(t);
{
    if n == 7 { panic!(); }
    n
}

// No clause: a panic out of the piece is refused, as before G1.
fn no_clause(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut i = 0;
    while i < n {
        /*@ req thread_token(t); //~should_fail
        ens thread_token(t);
        @*/
        may_panic(i);
        i += 1;
    }
}

// U does not hold at the panic: there the array is split in two.
fn split_at_site(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut base = [0u64; 4];
    let mut i = 0;
    //@ array_to_Array(&base);
    //@ Array_to_array(&base);
    //@ assert [1]array(?P, ?N, _);
    while i < n {
        /*@
        req thread_token(t) &*& array(P, N, _);
        ens thread_token(t) &*& array(P, N, _);
        on_unwind_ens thread_token(t) &*& array(P, N, _); //~should_fail
        @*/
        //@ array_split(P, 2);
        may_panic(i);
        //@ array_join(P);
        i += 1;
    }
    //@ array_to_Array(&base);
    //@ Array_to_array(&base);
}

// `on_unwind_ens false` while the body calls a function that may panic.
fn claims_no_panic(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut i = 0;
    while i < n {
        /*@
        req thread_token(t);
        ens thread_token(t);
        on_unwind_ens false; //~should_fail
        @*/
        may_panic(i);
        i += 1;
    }
}

// The body owns more than U says: at the panic it still holds the cell, which U does not mention (the fn's on_unwind_ens does not ask
// for it either, so only the loop's leak check sees it).
unsafe fn leaks(x: *mut u64, n: u64)
//@ req thread_token(?t) &*& *x |-> _;
//@ ens thread_token(t) &*& *x |-> _;
//@ on_unwind_ens thread_token(t);
{
    let mut i = 0;
    while i < n {
        /*@ req thread_token(t) &*& *x |-> _; //~should_fail
        ens thread_token(t) &*& *x |-> _;
        on_unwind_ens thread_token(t);
        @*/
        may_panic(i);
        i += 1;
    }
}

// U is not kept from one pass to the next: it says `i == old_i`, true at a panic in this pass, but `i` grows before a later pass.
fn not_kept(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut i = 0;
    while i < n {
        /*@
        req thread_token(t);
        ens thread_token(t);
        on_unwind_ens thread_token(t) &*& i == old_i; //~should_fail
        @*/
        may_panic(i);
        i += 1;
    }
}

// Loses the cell if it panics.
unsafe fn eat(x: *mut u64)
//@ req thread_token(?t) &*& *x |-> ?v;
//@ ens thread_token(t) &*& *x |-> v;
//@ on_unwind_ens thread_token(t);
{
    if *x == 7 {
        //@ leak *x |-> _;
        panic!();
    }
}

// The fn's on_unwind_ens asks for more than the frame plus U: at a panic the body has given the cell away (U is right not to
// mention it), so the fn cannot give it back.
unsafe fn fn_wants_more(x: *mut u64, n: u64)
//@ req thread_token(?t) &*& *x |-> _;
//@ ens thread_token(t) &*& *x |-> _;
//@ on_unwind_ens thread_token(t) &*& *x |-> _; //~should_fail
{
    let mut i = 0;
    while i < n {
        /*@
        req thread_token(t) &*& *x |-> _;
        ens thread_token(t) &*& *x |-> _;
        on_unwind_ens thread_token(t);
        @*/
        *x = i;
        eat(x);
        i += 1;
    }
}

// An ordinary `return` out of a req/ens loop, with the clause: refused as before G1.
fn returns(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut i = 0;
    while i < n {
        /*@
        req thread_token(t);
        ens thread_token(t);
        on_unwind_ens thread_token(t);
        @*/
        if i == 5 { return 9; }
        may_panic(i);
        i += 1;
    }
    0
} //~should_fail

fn main() {}
