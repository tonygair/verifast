// A requires/ensures loop's `old_x` must not be seen outside it (see ../loop_spec_old_exits.c and loop_spec_old_shadow.rs).
// Here: at the back edge, the next pass's `req` is checked with an enclosing loop's `old_x` or a ghost local `old_x`, not
// with this loop's; and on a panic out of an inner loop, the outer loop's `on_unwind_ens` sees the outer loop's `old_x`.
// Before, each function below verified though it is wrong (found by the attack round on the old_x fix, 2026-12-18).

#![allow(dead_code)]

unsafe fn never()
//@ req false;
//@ ens true;
{}

fn may_panic(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == n;
//@ on_unwind_ens thread_token(t);
{
    if n == 7 { panic!(); }
    n
}

// The inner loop's `req` names the OUTER loop's old_x (0): x <= 1 is false on the third inner pass.
unsafe fn back_edge_outer_old()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut x: u64 = 0;
    let mut o: u64 = 0;
    while o < 1 {
        /*@ req thread_token(t) &*& o <= 1 &*& x == 0; ens thread_token(t); @*/
        while x < 10 {
            /*@ req x <= old_x + 1; ens true; @*/ //~should_fail
            if x == 2 {
                never();
            }
            x = x + 1;
        }
        o = o + 1;
    }
}

// The same with a ghost local named old_x.
unsafe fn back_edge_ghost_local()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut x: u64 = 0;
    //@ let old_x = 0;
    while x < 10 {
        /*@ req thread_token(t) &*& x <= old_x + 1; ens thread_token(t); @*/ //~should_fail
        if x == 2 {
            never();
        }
        x = x + 1;
    }
}

// The fn promises *p is still 0 if it panics; it stores 1 and then panics in the inner loop. The outer `on_unwind_ens`
// `*p |-> old_x` is false (old_x is 0); it was "proved" with the inner loop's old_x (1).
unsafe fn panic_out_of_inner(p: *mut u64)
//@ req thread_token(?t) &*& *p |-> 0;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> 0;
{
    let mut x: u64 = 0;
    let mut o: u64 = 0;
    loop {
        /*@ req thread_token(t) &*& *p |-> x &*& x == 0 &*& o == 0; ens thread_token(t) &*& *p |-> _; on_unwind_ens thread_token(t) &*& *p |-> old_x; @*/ //~should_fail
        x = x + 1;
        *p = x;
        let mut j: u64 = 0;
        while j < 1 {
            /*@
            req thread_token(t) &*& *p |-> x;
            ens thread_token(t) &*& *p |-> x &*& x == old_x;
            on_unwind_ens thread_token(t) &*& *p |-> old_x;
            @*/
            x = x + 0;
            may_panic(7);
            j = j + 1;
        }
        o = o + 1;
        if o >= 1 { break; }
    }
}

/*@
// A lemma's requires/ensures loop whose body assigns `old_x`: `ens` still means x at the start of the pass. Before, this
// lemma verified and proved `false` (each pass adds 1 to x, so `ens x == old_x` is false).
lem assign_old_in_lemma()
    req true;
    ens false;
{
    let x = 0;
    while x < 1
        req 0 <= x &*& x <= 1;
        ens x == old_x; //~should_fail
        decreases 1 - x;
    {
        x = x + 1;
        old_x = x;
    }
    assume(false);
}

// A ghost local named old_x that the body assigns (second attack round on the old_x fix, 2026-12-18): the loop's own old_x
// bindings are removed by position, not by name, so the ghost local keeps the value the body gave it. Before, this lemma
// verified `ens result == 2`; run, it returns 1000.
lem ghost_local_assigned_exit() -> i32
    req true;
    ens result == 2; //~should_fail
{
    let x = 0;
    let old_x = 0;
    while x < 2
        req 0 <= x &*& x <= 2;
        ens true;
        decreases 2 - x;
    {
        x = x + 1;
        old_x = 1000;
    }
    return old_x;
}

lem ghost_local_assigned_exit_holds() -> i32
    req true;
    ens result == 1000;
{
    let x = 0;
    let old_x = 1000;
    while x < 2
        req 0 <= x &*& x <= 2 &*& old_x == 1000;
        ens true;
        decreases 2 - x;
    {
        x = x + 1;
        old_x = 1000;
    }
    return old_x;
}

// The back edge: the next pass's req reads the ghost local as the body left it (1000), not the loop's old_x.
lem ghost_local_assigned_back_edge()
    req true;
    ens true;
{
    let x = 0;
    let old_x = -1;
    while x < 2
        req old_x == x - 1 &*& 0 <= x &*& x <= 2; //~should_fail
        ens true;
        decreases 2 - x;
    {
        x = x + 1;
        old_x = 1000;
    }
}

lem ghost_local_assigned_back_edge_holds()
    req true;
    ens true;
{
    let x = 0;
    let old_x = -1;
    while x < 2
        req old_x == x - 1 &*& 0 <= x &*& x <= 2;
        ens true;
        decreases 2 - x;
    {
        x = x + 1;
        old_x = x - 1;
    }
}
@*/

// A loop's own `on_unwind_ens` may name its `old_x` (the G1 design). Like `ens`, it must hold for a panic in this pass
// or any later one: `*p` is then at least x at the start of this pass plus 1. (Outside the loop, on the panic path too, its
// `old_x` is gone: see panic_out_of_inner above.)
unsafe fn own_unwind_names_old(p: *mut u64)
//@ req thread_token(?t) &*& *p |-> 0;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _;
{
    let mut x: u64 = 0;
    while x < 3 {
        /*@ req thread_token(t) &*& *p |-> x &*& x <= 3; ens thread_token(t) &*& *p |-> x; on_unwind_ens thread_token(t) &*& *p |-> ?v &*& old_x + 1 <= v; @*/
        x = x + 1;
        *p = x;
        may_panic(x);
    }
}

fn main() {}
