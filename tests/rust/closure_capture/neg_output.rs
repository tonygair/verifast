// UNSOUND if accepted: a closure that captures `&mut u64` and returns it. Its output `&'x mut u64` has a lifetime that VeriFast's type of
// the closure does not determine, so the bound `F: FnOnce<()>` (with `Output = R`) that apply_out relies on is refused by the exporter
// (merged_types.rs, closure_determines_output): VeriFast might take the closure for one whose output has another lifetime.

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
