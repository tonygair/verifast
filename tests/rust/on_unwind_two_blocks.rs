// T5, Approved 2026-12-15. Refused: two `on_unwind` blocks for the same line. Run both ways.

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
    /*@ on_unwind { } @*/ /*@ on_unwind { } @*/ //~should_fail
    may_panic(n)
}

fn main() {}
