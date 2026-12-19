// verifast_options{ignore_unwind_paths}

// Ch10 design D (String::from_utf16_units: `for c in .. { let Ok(c) = c else { return Err(..) }; .. }`). A `return` inside a loop
// with a requires/ensures spec is a jump out of the loop. Without a mark, every such jump is the loop's normal exit: the loop's
// `ens` must hold there, and only `ens` is known after it. The ghost statement `leave_loop();` marks the path's next jump out
// of the innermost such loop as an early exit: it goes on with this pass's heap and the loop's frame, and `ens` is not used.
// What earlier passes kept back is forgotten (as a leak). A mark that is left over is refused by a leak check.
//
// Also (Ch10): a struct local whose address is taken and that is dropped on a return path by std::ptr::drop_in_place, whose
// contract leaves `*p |-> _` whole, is freed from that whole chunk.

#![allow(dead_code)]

struct K { k: u8 }

/*@
pred <K>.own(t, k) = true;
pred <H>.own(t, h) = <K>.own(t, h.k);

lem H_drop()
    req H_own(?_t, ?_v);
    ens <K>.own(_t, _v.k);
{
    open H_own(_t, _v);
}

lem H_send(t1: thread_id_t)
    req H_own(?t0, ?v);
    ens H_own(t1, v);
{
    open H_own(t0, v);
    open K_own(t0, v.k);
    close K_own(t1, v.k);
    close H_own(t1, v);
}
@*/

impl Drop for K {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?v &*& <K>.own(t, v);
    //@ ens thread_token(t) &*& (*self).k |-> v.k &*& struct_K_padding(self);
    {
        //@ open <K>.own(t, v);
        //@ open_points_to(self);
    }
}

// A struct with no Drop impl of its own and a field that needs drop: dropping it is a call of drop_in_place.
struct H { k: K }

unsafe fn touch(h: &mut H)
//@ req (*h).k |-> ?k;
//@ ens (*h).k |-> k;
{
}

// ---- Should pass ----

// An early return out of a for loop with a requires/ensures spec.
unsafe fn find7(a: usize, b: usize) -> usize
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    for x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it);
        ens thread_token(t) &*& iter |-> _;
        @*/
        if x == 7 {
            //@ leave_loop();
            return 1;
        }
    }
    0
}

// The early exit keeps this pass's heap and the frame: here the frame's `*p` and the value written in this pass.
unsafe fn write_then_leave(p: *mut u8, q: *mut u8, a: usize, b: usize)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 5 &*& *q |-> _;
{
    *p = 5;
    for x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *q |-> _;
        ens thread_token(t) &*& iter |-> _ &*& *q |-> _;
        @*/
        *q = 1;
        if x == 7 {
            //@ leave_loop();
            return;
        }
    }
}

// Nested loops: two marks leave both.
unsafe fn nested_leave_both(a: usize, b: usize) -> usize
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    for x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it);
        ens thread_token(t) &*& iter |-> _;
        @*/
        let mut j = 0;
        while j < b {
            /*@ req true; ens true; @*/
            if x == 7 {
                //@ leave_loop();
                //@ leave_loop();
                return 1;
            }
            j = j + 1;
        }
    }
    0
}

// A struct local whose address is taken, dropped by drop_in_place on an early return.
unsafe fn drop_local_on_return(b: bool) -> u8
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut h = H { k: K { k: 0 } };
    touch(&mut h);
    //@ close <K>.own(t, h.k);
    //@ close <H>.own(t, h);
    //@ close_points_to(&h);
    if b { return 1; }
    0
}

// ---- Should fail ----

// The first pass keeps `*c` back (only the first pass's `pre` has it). Leaving early in a later pass forgets it.
unsafe fn frame_lacks_what_ens_needs(c: *mut u8, a: usize, b: usize)
//@ req thread_token(?t) &*& *c |-> _;
//@ ens thread_token(t) &*& *c |-> _; //~should_fail
{
    let mut first = true;
    for x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& if first { *c |-> _ } else { true };
        ens thread_token(t) &*& iter |-> _ &*& if old_first { *c |-> _ } else { true };
        @*/
        if !first && x == 7 {
            //@ leave_loop();
            return;
        }
        first = false;
    }
}

// Without a mark, a return out of the loop is its normal exit: the loop's `ens` holds there, and after it only `ens` is
// known. The value the return set is not, so the function cannot return it.
unsafe fn no_mark(a: usize, b: usize) -> usize
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    for x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it);
        ens thread_token(t) &*& iter |-> _;
        @*/
        if x == 7 {
            return 1;
        }
    }
    0
} //~should_fail

// A mark outside any requires/ensures loop is left over at the end of the function.
unsafe fn mark_outside_loop()
//@ req true;
//@ ens true;
{
    //@ leave_loop();
} //~should_fail

// A mark on a path that goes round the loop again is left over at the end of the pass.
unsafe fn mark_on_non_exit_path(a: usize, b: usize)
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    for x in [a, b] {
        /*@ req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it); ens thread_token(t) &*& iter |-> _; @*/ //~should_fail
        //@ leave_loop();
    }
}

// Nested loops: one mark leaves only the inner loop; the outer loop's `ens` must then hold at the return, and it does not
// give the function's ens (`*q`).
unsafe fn nested_one_mark(q: *mut u8, a: usize, b: usize)
//@ req thread_token(?t) &*& *q |-> _;
//@ ens thread_token(t) &*& *q |-> _;
{
    for x in [a, b] {
        /*@ req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *q |-> _; ens thread_token(t) &*& iter |-> _; @*/ //~should_fail
        let mut j = 0;
        while j < b {
            /*@ req true; ens true; @*/
            if x == 7 {
                //@ leave_loop();
                return;
            }
            j = j + 1;
        }
        //@ leak *q |-> _;
        //@ assume(false);
    }
}

// The early exit ends the inner loop's `old_x` too (as every other exit does since fix-old-x-scope): the outer loop's
// `ens x == old_x` is checked against x at the start of the OUTER pass, which the pass increments, so it is refused. Before,
// the inner loop's `old_x` was still in front after the early exit, and the false `ens` was proved.
unsafe fn early_exit_ends_old(n: usize)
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
            if j == 0 {
                //@ leave_loop();
                break;
            }
            j = j + 1;
        }
        o = o + 1;
    }
}

// After an early exit, an enclosing ghost local named old_x is the one seen again (the loop's own old_x, x at the start of
// the pass, is removed by position, as on every other exit since 50a2e827).
unsafe fn early_exit_shows_ghost_old_again()
//@ req true;
//@ ens true;
{
    let mut x: usize = 0;
    //@ let old_x = 42;
    let mut j: usize = 0;
    while j < 1 {
        /*@ req j <= 1; ens x == old_x; @*/
        x = x + 0;
        if j == 0 {
            //@ leave_loop();
            break;
        }
        j = j + 1;
    }
    //@ assert old_x == 42;
}

// The same, with the false assertion that old_x is still the loop's own (x at the start of the pass, 0).
unsafe fn early_exit_loop_old_gone()
//@ req true;
//@ ens true;
{
    let mut x: usize = 0;
    //@ let old_x = 42;
    let mut j: usize = 0;
    while j < 1 {
        /*@ req j <= 1; ens x == old_x; @*/
        x = x + 0;
        if j == 0 {
            //@ leave_loop();
            break;
        }
        j = j + 1;
    }
    //@ assert old_x == 0; //~should_fail
}

fn main() {}
