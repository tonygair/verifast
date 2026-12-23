// ch16 G-B. What is refused when a panic leaves a loop with a loop spec. Run without -ignore_unwind_paths.
// Each body writes *c and puts it back before the pass ends, so only the path after a panic sees the changed value.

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

// The fn's on_unwind_ens lies about the frame: a panic out of the loop leaves *c as it was.
unsafe fn frame_lie<T>(c: *mut u64, n: usize)
//@ req thread_token(?t) &*& *c |-> ?c0;
//@ ens thread_token(t) &*& *c |-> c0;
//@ on_unwind_ens thread_token(t) &*& *c |-> ?c1 &*& c1 != c0; //~should_fail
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

// The loop's on_unwind_ens lies: *c is 5 at the panic.
unsafe fn u_lie<T>(c: *mut u64, n: usize)
//@ req thread_token(?t) &*& *c |-> ?c0;
//@ ens thread_token(t) &*& *c |-> c0;
//@ on_unwind_ens thread_token(t) &*& *c |-> c0;
{
    for i in 0..n {
        /*@
        req thread_token(t) &*& iter |-> ?r &*& *c |-> c0;
        ens thread_token(t) &*& iter |-> _ &*& *c |-> c0;
        on_unwind_ens thread_token(t) &*& iter |-> _ &*& *c |-> c0; //~should_fail
        @*/
        let old = *c;
        *c = 5;
        //@ close Tok(i);
        drop(get::<T>(i));
        *c = old;
    }
}

// The lie holds only on the path where the drop panics, which leaves the body by a jump to a cleanup block outside the loop.
// That jump has to show U (before ch16 G-B it had to show `ens`, and the error was on the `ens` line).
unsafe fn u_lie_at_cleanup_jump<T>(c: *mut u64, n: usize)
//@ req thread_token(?t) &*& *c |-> ?c0;
//@ ens thread_token(t) &*& *c |-> c0;
//@ on_unwind_ens thread_token(t) &*& *c |-> c0;
{
    for i in 0..n {
        /*@
        req thread_token(t) &*& iter |-> ?r &*& *c |-> c0;
        ens thread_token(t) &*& iter |-> _ &*& *c |-> c0;
        on_unwind_ens thread_token(t) &*& iter |-> _ &*& *c |-> c0; //~should_fail
        @*/
        let old = *c;
        //@ close Tok(i);
        let x = get::<T>(i);
        *c = 5;
        drop(x);
        *c = old;
    }
}

// The loop's on_unwind_ens does not give *c back: after the panic the fn does not have it.
unsafe fn frame_lost<T>(c: *mut u64, n: usize)
//@ req thread_token(?t) &*& *c |-> ?c0;
//@ ens thread_token(t) &*& *c |-> c0;
//@ on_unwind_ens thread_token(t) &*& *c |-> _; //~should_fail
{
    for i in 0..n {
        /*@
        req thread_token(t) &*& iter |-> ?r &*& *c |-> c0;
        ens thread_token(t) &*& iter |-> _ &*& *c |-> c0;
        on_unwind_ens thread_token(t) &*& iter |-> _;
        @*/
        //@ close Tok(i);
        drop(get::<T>(i));
    }
}

// The loop's on_unwind_ens says what an earlier pass left, for every pass: k only grows, so `old_k == k` at a panic
// in a later pass is false.
unsafe fn u_old_lie(n: usize)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut k = 0;
    while k < n {
        /*@
        req thread_token(t);
        ens thread_token(t);
        on_unwind_ens thread_token(t) &*& old_k == k; //~should_fail
        @*/
        k += 1;
        //@ close Tok(k);
        drop(get::<u8>(k));
    }
}

fn main() {}
