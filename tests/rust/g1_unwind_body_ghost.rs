// G1, Approved 2026-12-17 (prototype). U cannot name a ghost variable declared inside the body: it is not in scope at the loop
// (step 3 produces U there). Must be refused, in both runs.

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
    while i < n {
        /*@
        req thread_token(t);
        ens thread_token(t);
        on_unwind_ens thread_token(t) &*& g == old_i;
        @*/
        //@ let g = i;
        may_panic(i);
        i += 1;
    }
}

fn main() {}
