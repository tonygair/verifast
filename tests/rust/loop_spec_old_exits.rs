// A requires/ensures loop's `old_x` must not be seen outside it (see ../loop_spec_old_exits.c and loop_spec_old_shadow.rs).
// Here: at the back edge, the next pass's `req` is checked with an enclosing loop's `old_x` or a ghost local `old_x`, not
// with this loop's; and `ens` means the values at the start of the pass even if ghost code assigns `old_x`. (A loop's own
// `on_unwind_ens`, and the panic exit out of an inner loop, are not in this VeriFast: a requires/ensures loop here has no
// `on_unwind_ens`.) Before, each must-fail case below verified though it is wrong (found by the attack rounds on the old_x
// fix, 2026-12-18).

#![allow(dead_code)]

unsafe fn never()
//@ req false;
//@ ens true;
{}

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

// A REAL local named old_x, and a requires/ensures loop that assigns x: inside the body old_x is a ghost name (the loop's
// own), so ghost code could assign the real variable, and after the loop it kept the ghost value (VeriFast proved
// result == 42; run, this returns 0). Such a loop is refused (second attack round on the old_x fix).
fn real_old_x_written_by_ghost() -> u64
//@ req true;
//@ ens result == 42;
{
    let mut old_x: u64 = 0;
    let mut x: u64 = 0;
    while x < 1 {
        /*@ req x <= 1 &*& (x == 0 || old_x == 42); ens x == 1; @*/ //~should_fail
        x = x + 1;
        //@ old_x = 42;
    }
    old_x
}

// A real local old_y is fine when the loop does not assign y.
fn real_old_other_name() -> u64
//@ req true;
//@ ens result == 0;
{
    let old_y: u64 = 0;
    let mut x: u64 = 0;
    while x < 1 {
        /*@ req x <= 1; ens x == 1; @*/
        x = x + 1;
    }
    old_y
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

fn main() {}
