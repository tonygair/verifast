// SOUNDNESS. The same with a type called `std`.
#![no_std]
#![crate_type = "lib"]
#![allow(non_camel_case_types)]
pub struct std {} //~should_fail
impl std {
    pub unsafe fn f()
    //@ req true;
    //@ ens true;
    { }
}
