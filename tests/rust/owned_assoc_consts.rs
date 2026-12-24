// Ch28 K1: a use of an associated const of a trait that no other crate can reach, whose type is a primitive integer type, bool or
// a float type in every impl, is owned (std::verifast::unevaluated_constant_owned), also where its type is generic.
#![allow(dead_code)]

fn consume<T>(x: T)
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, x);
//@ ens thread_token(t);
{
}

mod m {
    // `pub`, but in a private module: not reachable from outside the crate.
    pub trait Int: Copy {
        const ZERO: Self;
        const WIDTH: u32;
        const SIGNED: bool;
    }
    impl Int for u16 { const ZERO: Self = 0; const WIDTH: u32 = 16; const SIGNED: bool = false; }
    impl Int for i64 { const ZERO: Self = 0; const WIDTH: u32 = 64; const SIGNED: bool = true; }

    pub trait Fl {
        const ONE: Self;
    }
    impl Fl for f32 { const ONE: Self = 1.0; }
    impl Fl for f64 { const ONE: Self = 1.0; }
}

use m::{Fl, Int};

// The const's type is the type parameter itself.
fn zero<T: Int>()
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
{
    consume(T::ZERO);
    consume(T::WIDTH);
    // LIMIT: a bool const is also owned by the rule, but passing a bool as a generic T value is refused today
    // ("No matching heap chunks: own(bool_typeid)"), for any bool, not only for consts. Not needed by Ch28.
    let _s = T::SIGNED;
}

fn one<T: Fl>()
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
{
    consume(T::ONE);
}

fn main() {}
