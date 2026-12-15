// T5, Approved 2026-12-15. With -ignore_unwind_paths there is no path after a panic, so S is only parsed: this file verifies in that run.
// (Without -ignore_unwind_paths, see on_unwind_refused.rs: the same S is refused.) Run with -ignore_unwind_paths only.

fn may_panic(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == n;
//@ on_unwind_ens thread_token(t);
{
    if n == 7 { panic!(); }
    n
}

fn f(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ on_unwind { assert false; }
    let r = may_panic(n);
    r
}

fn main() {}
