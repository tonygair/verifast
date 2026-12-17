// Merged release 2026-12-17: the two on_unwind forms side by side. `//@ on_unwind { S }` on a line of its own is for the site on the
// next line (T5); `f(..) /*@ on_unwind { S } @*/` is for that call (Part C). Each verifies alone (ok_line_form, ok_call_form); one
// call with both is refused with a message (a message check in testsuite.mysh), since both would run in an order the text does not show.

fn may_panic(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == n;
//@ on_unwind_ens thread_token(t);
{
    if n == 7 { panic!(); }
    n
}

fn ok_line_form(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ on_unwind { assert true; }
    may_panic(n)
}

fn ok_call_form(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let r = may_panic(n) /*@ on_unwind { assert true; } @*/;
    r
}

fn both(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ on_unwind { assert true; }
    let r = may_panic(n) /*@ on_unwind { assert true; } @*/;
    r
}

fn main() {}
