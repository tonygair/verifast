// A NonZero<usize> can be returned from a safe function.
#![allow(dead_code)]
use std::num::NonZero;

fn left(n: usize) -> Result<(), NonZero<usize>> {
    match NonZero::new(n) {
        None => {
            //@ close_tuple_0_own(_t);
            //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(_t, std::result::Result::Ok(std_tuple_0_ {}));
            Ok(())
        }
        Some(nz) => {
            //@ std::num::close_NonZero_usize_own(_t, nz);
            //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(_t, std::result::Result::Err(nz));
            Err(nz)
        }
    }
}

// It says nothing about another type.
unsafe fn other_type(nz: NonZero<u8>)
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <std::num::NonZero<u8>>.own(t, nz); //~should_fail
{
}

unsafe fn consistent(nz: NonZero<usize>)
//@ req thread_token(?t);
//@ ens false; //~should_fail
{
    //@ std::num::close_NonZero_usize_own(t, nz);
    //@ std::num::NonZero_usize_limits(nz);
    //@ leak <std::num::NonZero<usize>>.own(t, nz) &*& thread_token(t);
}

fn main() {}
