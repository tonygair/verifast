// verifast_options{skip_specless_fns}

// Must be REFUSED: a 1-tuple as a const generic argument. Its value tree has the same shape as a
// fieldless enum variant's (a branch with one leaf), but it is not one.

#![allow(incomplete_features)]
#![feature(adt_const_params)]
#![feature(unsized_const_params)]

fn takes_tuple<const P: (u8,)>()
//@ req true;
//@ ens true;
{
}

fn caller()
//@ req true;
//@ ens true;
{
    takes_tuple::<{ (1,) }>();
}

fn main() {}
