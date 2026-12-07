// VeriFast's rule for <*mut [T]>::as_mut_ptr (G282) is not for a fn or method of this crate with that name. (A module `std` at the root of the crate is
// refused: see std_lookalike.rs.)
#![feature(slice_ptr_get)]

mod outer {
    pub mod std {
        pub mod ptr {
            pub mod mut_ptr {
                pub trait Mine {
                    unsafe fn as_mut_ptr(self) -> *mut u8;
                    //@ req true;
                    //@ ens true;
                }

                impl Mine for *mut [u8] {
                    unsafe fn as_mut_ptr(self) -> *mut u8
                    //@ req true;
                    //@ ens result == 0;
                    {
                        0 as *mut u8
                    }
                }

                pub unsafe fn as_mut_ptr(this: *mut [u8]) -> *mut u8
                //@ req true;
                //@ ens result == 0;
                {
                    0 as *mut u8
                }
            }
        }
    }
}

use outer::std::ptr::mut_ptr::{as_mut_ptr, Mine};

unsafe fn my_fn(p: *mut [u8]) -> *mut u8
//@ req true;
//@ ens result == 0;
{
    as_mut_ptr(p)
}

unsafe fn my_fn_is_no_cast(p: *mut [u8]) -> *mut u8
//@ req true;
//@ ens result == p as *u8; //~should_fail
{
    as_mut_ptr(p)
}

unsafe fn my_method_is_no_cast(p: *mut [u8]) -> *mut u8
//@ req true;
//@ ens result == p as *u8; //~should_fail
{
    Mine::as_mut_ptr(p)
}

unsafe fn the_real_one(p: *mut [u8]) -> *mut u8
//@ req true;
//@ ens result == p as *u8;
{
    p.as_mut_ptr()
}

fn main() {}
