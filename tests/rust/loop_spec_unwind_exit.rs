// ch16 G-B. A panic that leaves a loop with a loop spec (`req`/`ens`). Run without -ignore_unwind_paths. Must pass.
// The path after a panic leaves the body either by `return unwinding()` or by a jump to a cleanup block outside the
// loop (as for `drop(get::<T>(i))`, the shape of Skip::__iterator_get_unchecked in Ch16). Either way the frame (what the
// loop's `req` did not take) is as at the loop's start, and the loop's own chunks are given back:
// with `on_unwind_ens U` on the loop, U, which the panicking pass has to show (G1 step 1, and now the same at a jump to a
// cleanup block, which before took the loop's `ens` instead). Without the clause, a panic by `return unwinding()` is
// refused, as G1 decided (g1_unwind_loops_refused.rs), and a jump to a cleanup block goes through `ens` (loop_spec_unwind.rs).
// See loop_spec_unwind_exit_refused.rs for what is refused.

/*@
pred Tok(i: usize) = true;
@*/

unsafe fn get<T>(i: usize) -> T
//@ req thread_token(?t) &*& Tok(i);
//@ ens thread_token(t) &*& <T>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    //@ open Tok(i);
    panic!()
}

fn may_panic(i: usize)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    if i == 7 { panic!(); }
}

// *c is in the frame: after a panic out of the loop it is as at the loop's start.
unsafe fn with_u_frame<T>(c: *mut u64, n: usize)
//@ req thread_token(?t) &*& *c |-> ?c0;
//@ ens thread_token(t) &*& *c |-> c0;
//@ on_unwind_ens thread_token(t) &*& *c |-> c0;
{
    for i in 0..n {
        /*@
        req thread_token(t) &*& iter |-> ?r;
        ens thread_token(t) &*& iter |-> _;
        on_unwind_ens thread_token(t) &*& iter |-> _;
        @*/
        //@ close Tok(i);
        drop(get::<T>(i));
    }
}

// A `while` loop whose body calls a fn that may panic (`return unwinding()` in the body).
unsafe fn with_u_while(c: *mut u64, n: usize)
//@ req thread_token(?t) &*& *c |-> ?c0;
//@ ens thread_token(t) &*& *c |-> c0;
//@ on_unwind_ens thread_token(t) &*& *c |-> c0;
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

// With on_unwind_ens on the loop, and *c in the loop's footprint, changed by the body: U gives it back, with its value at
// the panic unknown. The panic is a jump to a cleanup block (the drop) or out of the body (the call).
unsafe fn with_u_footprint<T>(c: *mut u64, n: usize)
//@ req thread_token(?t) &*& *c |-> ?c0;
//@ ens thread_token(t) &*& *c |-> _;
//@ on_unwind_ens thread_token(t) &*& *c |-> _;
{
    for i in 0..n {
        /*@
        req thread_token(t) &*& iter |-> ?r &*& *c |-> _;
        ens thread_token(t) &*& iter |-> _ &*& *c |-> _;
        on_unwind_ens thread_token(t) &*& iter |-> _ &*& *c |-> _;
        @*/
        *c = i as u64;
        //@ close Tok(i);
        drop(get::<T>(i));
    }
}

// U names old_x: the loop's variable k only grows, also on the path after a panic.
unsafe fn with_u_old(n: usize) -> usize
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut k = 0;
    while k < n {
        /*@
        req thread_token(t);
        ens thread_token(t) &*& old_k <= k;
        on_unwind_ens thread_token(t) &*& old_k <= k;
        @*/
        may_panic(k);
        k += 1;
    }
    k
}

fn main() {}
