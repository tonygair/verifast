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
@*/

fn main() {}
