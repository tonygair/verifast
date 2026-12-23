// Must-fail (exporter): as neg_output_struct_bound.rs, but an impl's where-clause relies on the closure's Fn* bound: the call of
// `<W<C> as Run>::run` relies on `C: FnOnce<()>` with `Output = R` through the impl, where nothing ties R's lifetime to the capture's.

trait Run {
    type Out;
    fn run(self) -> Self::Out;
}

struct W<F>(F);

// Makes rustc infer FnOnce for the closure. Its own bound is a where-clause of a called fn, which is allowed.
fn once<R, F: FnOnce() -> R>(f: F) -> F {
    f
}

impl<R, F: FnOnce() -> R> Run for W<F> {
    type Out = R;
    fn run(self) -> R {
        (self.0)()
    }
}

unsafe fn use_it(n: &mut u64)
//@ req thread_token(?t) &*& *n |-> ?n0;
//@ ens thread_token(t);
{
    let w = W(once(|| &mut *n));
    let _r = w.run();
    //@ assume(false);
}

fn main() {}
