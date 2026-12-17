// The ownership predicates of a projection type (`<S as Strat>::Output`), as needed for the
// generated contract of a safe function that takes or returns one. As for a type parameter, they are
// the general type predicates applied to the projection type's typeid.

trait Strat {
    type Output;
}

fn id_spec<S: Strat>(x: S::Output) -> S::Output
//@ req < <S as Strat>::Output>.own(currentThread, x);
//@ ens < <S as Strat>::Output>.own(currentThread, result);
{
    x
}

fn call_id<S: Strat>(x: S::Output) -> S::Output
//@ req < <S as Strat>::Output>.own(currentThread, x);
//@ ens < <S as Strat>::Output>.own(currentThread, result);
{
    id_spec::<S>(x)
}

// The result's ownership is required by the safe function's contract and cannot be dropped.
fn id_no_own<S: Strat>(x: S::Output) -> S::Output //~should_fail
//@ req < <S as Strat>::Output>.own(currentThread, x);
//@ ens true;
{
    x
}

fn main() {}
