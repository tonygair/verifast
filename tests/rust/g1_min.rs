// G1, Approved 2026-12-17 (prototype). The smallest case: a req/ens loop whose body calls a function that may panic. With
// `on_unwind_ens` on the loop spec, the path after the panic leaves the loop. Must pass with and without -ignore_unwind_paths.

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
        on_unwind_ens thread_token(t);
        @*/
        may_panic(i);
        i += 1;
    }
}

fn main() {}
