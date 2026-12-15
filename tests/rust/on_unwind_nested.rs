// T5, Approved 2026-12-15. Refused: an `on_unwind` block inside other ghost code (here a ghost block). Run both ways.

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
    //@ { on_unwind { } } // refused here, by the parser (a parse error, so the run list expects this file to fail: !verifast)
    may_panic(n)
}

fn main() {}
