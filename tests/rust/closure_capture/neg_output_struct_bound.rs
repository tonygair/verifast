// Must-fail (exporter): a closure whose output's lifetime is tied to its capture's (see output_tied.rs) may have its Fn* bound relied on
// only by a where-clause of a called fn, where the call ties the output's lifetime. Here a struct's where-clause relies on it: nothing
// would tie R's lifetime to the capture's, so R could be named `&'static mut u64` (merged_types.rs, `direct`).

struct Holder<R, F: FnOnce() -> R> {
    f: F,
    r: Option<R>,
}

unsafe fn hold(n: &mut u64)
//@ req thread_token(?t) &*& *n |-> ?n0;
//@ ens thread_token(t);
{
    let _h = Holder { f: || &mut *n, r: None };
    //@ assume(false);
}

fn main() {}
