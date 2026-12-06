// SOUNDNESS. The same with a type called `std`.
#![no_std]
#![crate_type = "lib"]
#![allow(non_camel_case_types)]
pub struct std {}
impl std {
    pub unsafe fn f() //~should_fail
    //@ req true;
    //@ ens true;
    { }
}
