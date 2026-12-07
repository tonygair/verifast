// SOUNDNESS (G375): the foreign fn g that the fn f declares, which has no spec, got the spec of the fn g of the trait f.
#![allow(dead_code, non_camel_case_types)]
pub unsafe trait f {
    unsafe fn g(x: u8) -> u8;
    //@ req true;
    //@ ens result == 0;
}

pub unsafe fn f()
//@ req true;
//@ ens true;
{
    unsafe extern "C" {
        fn g(x: u8) -> u8; //~should_fail
    }
    let r = g(5);
    if r != 0 { *(8 as *mut u8) = 1; }
}

fn main() {}
