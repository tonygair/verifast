// SOUNDNESS (G226): the preprocessor adds helper fns, which are not verified, with names that start with VeriFast_ or VF_.
// Another fn with such a name was not verified either.

#![allow(non_snake_case)]

pub fn VF_boom() //~should_fail
{
    unsafe { *(8 as *mut u8) = 1; }
}

fn main() {}
