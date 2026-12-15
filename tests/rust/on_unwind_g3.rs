// T5, Approved 2026-12-15. G3: a local struct with an array field that a callee gives back whole (`*x |-> v`) on the path after a panic.
// VeriFast frees a struct local field by field, so that path needs `open_points_to`, which an `on_unwind` block for the call runs.
// Run both ways: without -ignore_unwind_paths the block is run on the path after the panic; with it, there is no such path.

struct A { n: u64, d: [u64; 4] }

unsafe fn fa(x: *mut A)
//@ req thread_token(?t) &*& *x |-> ?v;
//@ ens thread_token(t) &*& *x |-> v;
//@ on_unwind_ens thread_token(t) &*& *x |-> v;
{
    if (*x).n == 7 { panic!(); }
}

unsafe fn ca(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut a = A { n, d: [0; 4] };
    //@ close_points_to(&a);
    //@ on_unwind { open_points_to(&a); }
    fa(&mut a as *mut A);
    //@ open_points_to(&a);
}

// The same with a multi-line block.
unsafe fn ca_multiline(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut a = A { n, d: [0; 4] };
    //@ close_points_to(&a);
    /*@
    on_unwind {
        open_points_to(&a);
    }
    @*/
    fa(&mut a as *mut A);
    //@ open_points_to(&a);
}

fn main() {}
