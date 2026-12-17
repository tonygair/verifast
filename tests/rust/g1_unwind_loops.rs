// G1, Approved 2026-12-17 (prototype). `on_unwind_ens U;` after the `req` and `ens` of a loop or block specification: if a panic
// leaves the piece, U holds for what the piece owns. Must pass with and without -ignore_unwind_paths.

fn may_panic(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == n;
//@ on_unwind_ens thread_token(t);
{
    if n == 7 { panic!(); }
    n
}

unsafe fn bump(x: *mut u64)
//@ req thread_token(?t) &*& *x |-> ?v;
//@ ens thread_token(t) &*& *x |-> v;
//@ on_unwind_ens thread_token(t) &*& *x |-> v;
{
    if *x == 7 { panic!(); }
}

// The smallest case: a `while` loop whose body calls a function that may panic.
fn walk(n: u64)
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
        may_panic(i);
        i += 1;
    }
}

// The shape of bignum's `from_u64`: a local array written at an index that may be out of bounds (a panic at the index check).
fn from_u64_like(mut v: u64) -> usize
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut base = [0u64; 4];
    let mut sz = 0;
    //@ array_to_Array(&base);
    //@ Array_to_array(&base);
    //@ assert [1]array(?P, ?N, _);
    while v > 0 {
        /*@
        req array(P, N, _);
        ens array(P, N, _);
        on_unwind_ens array(P, N, _);
        @*/
        //@ if sz < N { array_split(P, sz); open array(P + sz, N - sz, _); }
        base[sz] = v;
        //@ if sz < N { close array(P + sz, N - sz, _); array_join(P); }
        v = v >> 8;
        sz += 1;
    }
    //@ array_to_Array(&base);
    //@ Array_to_array(&base);
    sz
}

// U may name `old_x`: here the counter only grows, and U says so (checked at the panic, and from one pass to the next).
fn counts(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut i = 0;
    while i < n {
        /*@
        req thread_token(t);
        ens thread_token(t) &*& old_i <= i;
        on_unwind_ens thread_token(t) &*& old_i <= i;
        @*/
        may_panic(i);
        i += 1;
    }
    i
}

// A `for` loop over an iterator (the spec is moved to the loop's head).
fn for_each(n: usize)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let range = 0..=n;
    for i in range {
        /*@
        req thread_token(t) &*& iter |-> ?r;
        ens thread_token(t) &*& iter |-> _;
        on_unwind_ens thread_token(t) &*& iter |-> _;
        @*/
        may_panic(i as u64);
    }
}

// The block form, as in Dragon's `format_exact`: `loop { /*@ req ..; ens ..; on_unwind_ens ..; @*/ ..; break; }`.
fn blk(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut r = 0;
    //@ assert true; // starts a new basic block
    loop {
        /*@
        req thread_token(t);
        ens thread_token(t);
        on_unwind_ens thread_token(t);
        @*/
        if n <= 100 {
            r = may_panic(n);
        }
        break;
    }
    r
}

// Two nested req/ens loops: a panic in the inner one leaves it with the inner U, then the outer one with the outer U.
unsafe fn nested(x: *mut u64, n: u64)
//@ req thread_token(?t) &*& *x |-> ?v;
//@ ens thread_token(t) &*& *x |-> v;
//@ on_unwind_ens thread_token(t) &*& *x |-> v;
{
    let mut i = 0;
    while i < n {
        /*@
        req thread_token(t) &*& *x |-> v;
        ens thread_token(t) &*& *x |-> v;
        on_unwind_ens thread_token(t) &*& *x |-> v;
        @*/
        let mut j = 0;
        while j < n {
            /*@
            req thread_token(t) &*& *x |-> v;
            ens thread_token(t) &*& *x |-> v;
            on_unwind_ens thread_token(t) &*& *x |-> v;
            @*/
            bump(x);
            j += 1;
        }
        i += 1;
    }
}

// A T5 `on_unwind` block in the body opens what U asks for: at the panic the cell is inside a predicate.
//@ pred wrapped(x: *u64, v: u64) = *x |-> v;
unsafe fn wrap_then_open(x: *mut u64, n: u64)
//@ req thread_token(?t) &*& *x |-> ?v;
//@ ens thread_token(t) &*& *x |-> v;
//@ on_unwind_ens thread_token(t) &*& *x |-> v;
{
    let mut i = 0;
    while i < n {
        /*@
        req thread_token(t) &*& *x |-> v;
        ens thread_token(t) &*& *x |-> v;
        on_unwind_ens thread_token(t) &*& *x |-> v;
        @*/
        //@ close wrapped(x, v);
        //@ on_unwind { open wrapped(x, v); }
        may_panic(i);
        //@ open wrapped(x, v);
        i += 1;
    }
}

// A block of the body that the panic leaves (a `let_lft` block around the call) does not hide the path.
fn in_inner_block(n: u64)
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
        {
            let k = i + 1;
            may_panic(k);
        }
        i += 1;
    }
}

fn main() {}
