// Projection types are unified component-wise; type parameters are compared by name, as elsewhere. A callee's type
// parameters are replaced by the call's type arguments before unification, so a callee's `T` is never confused with
// a caller's `T`, and two distinct type parameters never unify.

pub trait Tr {
    type A;
}

/*@

fix proj_id<T>(x: <T as Tr>::A) -> <T as Tr>::A { x }

// The callee's `T` is instantiated with the caller's `U`.
fix via_u<U>(x: <U as Tr>::A) -> <U as Tr>::A { proj_id::<U>(x) }

// Two distinct type parameters: rejected.
lem t_to_u<T, U>(x: <T as Tr>::A) -> <U as Tr>::A
    req true;
    ens true;
{
    return x; //~should_fail
}

// The callee's `T` is the caller's `U` here, not the caller's `T`: rejected.
lem same_name<T, U>(x: <U as Tr>::A) -> <T as Tr>::A
    req true;
    ens true;
{
    return proj_id::<U>(x); //~should_fail
}

@*/

fn main() {}
