// verifast_options{skip_specless_fns}

// Must be REFUSED: a struct value with one scalar field as a const generic argument. Its value
// tree has the same shape as a fieldless enum variant's (a branch with one leaf), but it is not one.

#![allow(incomplete_features)]
#![feature(adt_const_params)]

use std::marker::ConstParamTy;

#[derive(ConstParamTy, PartialEq, Eq)]
struct Wrap(u8);

fn takes_wrap<const W: Wrap>()
//@ req true;
//@ ens true;
{
}

fn caller()
//@ req true;
//@ ens true;
{
    takes_wrap::<{ Wrap(1) }>();
}

fn main() {}
