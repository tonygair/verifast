// verifast_options{skip_specless_fns}

// Must be REFUSED: a fieldless enum variant whose discriminant (7) differs from its index (1).
// Mapping it to its index would let a spec that reads int_of_const as the discriminant be wrong.

#![allow(incomplete_features)]
#![feature(adt_const_params)]

use std::marker::ConstParamTy;

#[derive(ConstParamTy, PartialEq, Eq)]
enum Code { A = 5, B = 7 }

fn takes_code<const C: Code>()
//@ req true;
//@ ens true;
{
}

fn caller()
//@ req true;
//@ ens true;
{
    takes_code::<{ Code::B }>();
}

fn main() {}
