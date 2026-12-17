// A projection on a concrete type, `<K as Strat>::Output`, is the type that K's impl of the crate's
// trait Strat defines (here u32), e.g. at a call of a generic function returning `S::Output` with
// S = K. Different impls define different types.

trait Strat {
    type Output;
    unsafe fn make(a: u32) -> Self::Output;
    //@ req true;
    //@ ens true;
}

enum K {}

impl Strat for K {
    type Output = u32;
    unsafe fn make(a: u32) -> u32 { a }
}

enum L {}

impl Strat for L {
    type Output = bool;
    unsafe fn make(a: u32) -> bool { a == 0 }
}

unsafe fn gen<S: Strat>(a: u32) -> S::Output
//@ req true;
//@ ens true;
{
    S::make(a)
}

unsafe fn use_k() -> u32
//@ req true;
//@ ens true;
{
    let x: u32 = gen::<K>(1);
    x / 2
}

unsafe fn use_l() -> bool
//@ req true;
//@ ens true;
{
    gen::<L>(1)
}

// <L as Strat>::Output is not <K as Strat>::Output.
unsafe fn same_output_wrong() -> bool
//@ req true;
//@ ens true;
{
    let b = gen::<L>(1);
    //@ assert typeid(< L as Strat>::Output) == typeid(< K as Strat>::Output); //~should_fail
    b
}

fn main() {}
