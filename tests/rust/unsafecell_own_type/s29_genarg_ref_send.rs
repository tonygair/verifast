// SHOULD FAIL. Source: cell_genargs.rs bad_ref_send. Position: explicit generic argument &UnsafeCell<u8>, which is not Send.
#![allow(dead_code)]
use std::cell::UnsafeCell;

unsafe fn needs_send<S>()
//@ req is_Send(typeid(S)) == true;
//@ ens true;
{}

fn bad() { unsafe { needs_send::<&UnsafeCell<u8>>(); } }

fn main() {}
