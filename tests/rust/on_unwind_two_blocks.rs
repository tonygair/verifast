// T5, Approved 2026-12-15. Refused: two `on_unwind` blocks for the same line. Run both ways.
// Merged release 2026-12-17: the first block starts its line, so it is the line form (T5); the second follows other code on
// its line, so it is the form for directly after a call (Part C), and is refused as not directly after a call (a message
// check in testsuite.mysh). Two blocks of the line form cannot end on one line.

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
    /*@ on_unwind { } @*/ /*@ on_unwind { } @*/
    may_panic(n)
}

fn main() {}
