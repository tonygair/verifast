// G1, Approved 2026-12-17 (prototype). `on_unwind_ens` is refused on an `inv` loop: such a loop has one frame and the fn's own
// on_unwind_ens is checked at a panic in it. Must be refused, in both runs.

fn may_panic(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == n;
//@ on_unwind_ens thread_token(t);
{
    if n == 7 { panic!(); }
    n
}

fn walk(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut i = 0;
    loop {
        /*@
        inv thread_token(t);
        on_unwind_ens thread_token(t);
        @*/
        if i >= n { break; }
        may_panic(i);
        i += 1;
    }
}

fn main() {}
