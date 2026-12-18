// On the normal exit of a requires/ensures loop or block, the loop's `ens` is assumed with `old_x` meaning the value of
// `x` at the start of the loop (iteration). That binding must win over any earlier binding named `old_x`: a ghost local
// the user calls `old_x`, or the `old_x` of an enclosing requires/ensures loop that also assigns `x`. Otherwise `ens` is
// assumed with the wrong value, possibly `false`, and the code after the loop is not checked.
//
// Each `never()` call below must be refused with "Cannot prove false" (its precondition is `false`). If the wrong
// `old_x` were used, the path after the loop would be vacuous and the call would verify.

unsafe fn never()
//@ req false;
//@ ens true;
{}

// A ghost local named `old_x`, declared after `x`.
unsafe fn ghost_named_old()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut x: u64 = 0;
    //@ let old_x = 1;
    loop {
        /*@
        req thread_token(t) &*& x == 0;
        ens thread_token(t) &*& old_x == 0;
        @*/
        x = 0;
        break;
    }
    never(); //~should_fail
}

// After the loop, `old_x` is the ghost local's (1) again: the loop's `old_x` (0) is for its `ens` only, and is gone after it.
unsafe fn ghost_named_old_after()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut x: u64 = 0;
    //@ let old_x = 1;
    loop {
        /*@
        req thread_token(t) &*& x == 0;
        ens thread_token(t) &*& old_x == 0 &*& x == 2;
        @*/
        x = 2;
        break;
    }
    //@ assert old_x == 1 &*& x == 2;
}

// Nested requires/ensures loops that both assign `x`: on the inner loop's exit, `old_x` is the inner loop's, not the
// outer loop's.
unsafe fn nested_old(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut x: u64 = 0;
    let mut i: u64 = 0;
    while i < n {
        /*@
        req thread_token(t) &*& x == 0;
        ens thread_token(t);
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
            ens thread_token(t) &*& x == 1 &*& old_x == 1;
            @*/
            x = 1;
            j += 1;
        }
        never(); //~should_fail
        x = 0;
        i += 1;
    }
}

// Nested requires/ensures loops where the inner loop assigns `x`: its `old_x` is gone after it, so at the outer loop's back
// edge `old_x` in the outer `ens` is x at the start of the OUTER pass. The outer pass adds 1 to x, so `ens x == old_x` is
// false and must be refused. (Before, the inner loop's binding was still in front: the false `ens` was proved, the code after
// the loop went unchecked, and `never()` below verified. Found by the attack round on Ch10's loop changes, 2026-12-18.)
unsafe fn nested_inner_old_outlives(n: usize)
//@ req thread_token(?t) &*& n <= 100;
//@ ens thread_token(t);
{
    let mut x: usize = 0;
    let mut o: usize = 0;
    while o < n {
        /*@ req thread_token(t) &*& o <= n &*& x <= o; ens thread_token(t) &*& x == old_x; @*/ //~should_fail
        x = x + 1;
        let mut j: usize = 0;
        while j < 1 {
            /*@ req j <= 1; ens x == old_x; @*/
            x = x + 0;
            j = j + 1;
        }
        o = o + 1;
    }
    if x != 0 {
        never();
    }
}

// The same shape where the outer `ens` holds: each pass leaves x as it found it.
unsafe fn nested_inner_old_ok(n: usize)
//@ req thread_token(?t) &*& n <= 100;
//@ ens thread_token(t);
{
    let mut x: usize = 0;
    let mut o: usize = 0;
    while o < n {
        /*@ req thread_token(t) &*& o <= n; ens thread_token(t) &*& x == old_x; @*/
        let mut j: usize = 0;
        while j < 1 {
            /*@ req j <= 1; ens x == old_x; @*/
            x = x + 0;
            j = j + 1;
        }
        o = o + 1;
    }
    //@ assert x == 0;
}

fn main() {}
