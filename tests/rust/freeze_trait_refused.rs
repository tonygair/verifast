// What stays refused when a trait demands `Self: Freeze` (see freeze_trait.rs). A verified caller through a trait proves only the trait fn's
// contract. So an impl fn may use `is_Freeze(typeid(T))` only if the trait fn's contract asks for it.

#![feature(freeze)]
#![feature(specialization)]
#![allow(dead_code)]
#![allow(incomplete_features)]

use std::marker::Freeze;

trait Marker {}
impl<T: Freeze> Marker for T {}

// Only the impl has the bound. Here, the trait's contract can't ask for the fact either.
mod only_impl {
    trait Op {
        fn op(x: *mut Self); //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
        //@ ens thread_token(t);
    }
    impl<T: super::Marker> Op for T {
        fn op(_x: *mut T) //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
        //@ ens thread_token(t);
        {}
    }
}

// The trait's only impl is for all Freeze types, but the trait itself has no bound.
mod op_is_like_marker {
    trait Op {
        fn op(x: *mut Self); //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
        //@ ens thread_token(t);
    }
    impl<T: super::Freeze> Op for T {
        fn op(_x: *mut T) //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
        //@ ens thread_token(t);
        {}
    }
}

// The trait fn's contract doesn't ask for the fact. It is refused itself, because it doesn't give what the generated contract asks for, and so is
// the impl fn, which asks for more.
mod trait_fn_does_not_ask {
    trait Op: super::Marker {
        fn op(x: *mut Self); //~should_fail
        //@ req thread_token(?t) &*& t == currentThread;
        //@ ens thread_token(t);
    }
    impl<T: super::Marker> Op for T {
        fn op(_x: *mut T)
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true; //~should_fail
        //@ ens thread_token(t);
        {}
    }
}

// The same with two impls, where one specializes the other and is in another module.
mod two_versions {
    pub trait CopyMarker {}
    impl<T: Copy> CopyMarker for T {}

    pub(crate) trait Op: super::Marker {
        fn op(x: *mut Self); //~should_fail
        //@ req thread_token(?t) &*& t == currentThread;
        //@ ens thread_token(t);
    }
    impl<T: super::Marker> Op for T {
        default fn op(_x: *mut T)
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true; //~should_fail
        //@ ens thread_token(t);
        {}
    }
    mod inner {
        impl<T: crate::Marker + super::CopyMarker> super::Op for T {
            fn op(_x: *mut T)
            //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true; //~should_fail
            //@ ens thread_token(t);
            {}
        }
    }
}

// Callers through the trait that don't have the fact: a generic one, and one for a concrete type.
mod callers {
    trait Op: super::Marker {
        fn op(x: *mut Self);
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
        //@ ens thread_token(t);
    }
    impl<T: super::Marker> Op for T {
        fn op(_x: *mut T)
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
        //@ ens thread_token(t);
        {}
    }
    fn generic<T: Op>(x: *mut T)
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t);
    {
        T::op(x); //~should_fail
    }
    fn concrete(x: *mut u8)
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t);
    {
        <u8 as Op>::op(x); //~should_fail
    }
}

// The trait fn has no contract: callers have to prove the generated one.
mod caller_generated {
    trait Op: super::Marker {
        fn op(x: *mut Self);
    }
    fn generic<T: Op>(x: *mut T)
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t);
    {
        T::op(x); //~should_fail
    }
}

// An impl fn without a contract of its own doesn't get the fact, whether the trait fn's contract asks for it or not.
mod impl_fn_without_contract {
    trait Op: super::Marker {
        fn op(x: *mut Self); //~should_fail
        //@ req thread_token(?t) &*& t == currentThread;
        //@ ens thread_token(t);
    }
    impl<T: super::Marker> Op for T {
        fn op(_x: *mut T) {
            //@ assert is_Freeze(typeid(T)) == true; //~should_fail
        }
    }
    trait Asks: super::Marker {
        fn op(x: *mut Self);
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
        //@ ens thread_token(t);
    }
    impl<T: super::Marker> Asks for T {
        fn op(_x: *mut T) {
            //@ assert is_Freeze(typeid(T)) == true; //~should_fail
        }
    }
}

// The bound is on another parameter of the trait.
mod other_param {
    trait Op<U: super::Marker> {
        fn op(x: *mut Self, y: *mut U); //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
        //@ ens thread_token(t);
    }
    impl<U: super::Marker, T> Op<U> for T {
        fn op(_x: *mut T, _y: *mut U) //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
        //@ ens thread_token(t);
        {}
    }
}

// The trait's bound gives the fact for `Self` only, not for the trait's or the impl's other parameters.
mod only_self {
    trait Op<U: super::Marker>: super::Marker {
        fn op(x: *mut Self, y: *mut U); //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true &*& is_Freeze(typeid(U)) == true;
        //@ ens thread_token(t);
    }
    impl<U: super::Marker, T: super::Marker> Op<U> for T {
        fn op(_x: *mut T, _y: *mut U) //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true &*& is_Freeze(typeid(U)) == true;
        //@ ens thread_token(t);
        {}
    }
}

// Bounds that only look like Freeze: by name, public, with two impls.
mod name_only {
    trait Freeze {}
    impl<T> Freeze for T {}
    trait Op: Freeze {
        fn op(x: *mut Self); //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
        //@ ens thread_token(t);
    }
    impl<T> Op for T {
        fn op(_x: *mut T) //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
        //@ ens thread_token(t);
        {}
    }
}

pub trait Public {}
impl<T: Freeze> Public for T {}

mod public {
    trait Op: super::Public {
        fn op(x: *mut Self); //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
        //@ ens thread_token(t);
    }
    impl<T: super::Public> Op for T {
        fn op(_x: *mut T) //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
        //@ ens thread_token(t);
        {}
    }
}

mod two_impls {
    trait TwoImpls {}
    impl<T: super::Freeze> TwoImpls for T {}
    impl TwoImpls for u8 {}
    trait Op: TwoImpls {
        fn op(x: *mut Self); //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
        //@ ens thread_token(t);
    }
    impl<T: TwoImpls> Op for T {
        fn op(_x: *mut T) //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
        //@ ens thread_token(t);
        {}
    }
}

// Only the supertrait has the bound. rustc guarantees Freeze here too, but only the trait's own bounds count.
mod two_steps {
    trait Middle: super::Marker {}
    impl<T: super::Marker> Middle for T {}
    trait Op: Middle {
        fn op(x: *mut Self); //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
        //@ ens thread_token(t);
    }
    impl<T: Middle> Op for T {
        fn op(_x: *mut T) //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
        //@ ens thread_token(t);
        {}
    }
}

// The self type isn't a type parameter: a struct around T, which can be Freeze when T isn't, and a reference.
mod not_a_param {
    struct W<T> { p: *mut T }
    trait Op: super::Marker {
        fn op(x: *mut Self);
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
        //@ ens thread_token(t);
    }
    impl<T> Op for W<T> {
        fn op(_x: *mut W<T>) //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true; //~should_fail
        //@ ens thread_token(t);
        {}
    }
    impl<'a, T> Op for &'a T {
        fn op(_x: *mut &'a T) //~should_fail
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true; //~should_fail
        //@ ens thread_token(t);
        {}
    }
}

// A default body is verified against its own contract, and the trait's bound doesn't count in it.
mod default_body {
    trait Op: super::Marker {
        fn without_contract(_x: *mut Self) {
            //@ assert is_Freeze(typeid(Self)) == true; //~should_fail
        }
        fn with_contract(_x: *mut Self)
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true; //~should_fail
        //@ ens thread_token(t);
        {}
    }
    impl<T: super::Marker> Op for T {
        fn without_contract(_x: *mut T) {
            //@ assert is_Freeze(typeid(T)) == true; //~should_fail
        }
    }
}

fn main() {}
