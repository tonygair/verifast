// UNSOUND if accepted as it was before 2026-12-23: a closure that captures `&mut u64` and returns it. Its output `&'x mut u64` has a
// lifetime that VeriFast's type of the closure did not determine, so the bound `F: FnOnce<()>` (with `Output = R`) that apply_out relies
// on was refused by the exporter (merged_types.rs, closure_determines_output). Since 2026-12-23 the output's lifetime is tied to the
// capture's (closure_ties.rs), and the call must name it: without ghost generic arguments it is refused ("every lifetime in its generic
// arguments must be known"). With them, see output_tied.rs and neg_output_tied.rs.

unsafe fn apply_out<R, F: FnOnce() -> R>(f: F) -> R
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& <R>.own(t, result);
{
    //@ close_tuple_0_own(t);
    f()
}

unsafe fn returns_capture(n: &mut u64)
//@ req thread_token(?t) &*& *n |-> ?n0;
//@ ens thread_token(t);
{
    let _r = apply_out(|| &mut *n);
    //@ assume(false);
}

fn main() {}
