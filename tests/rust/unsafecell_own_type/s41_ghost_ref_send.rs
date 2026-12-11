// SHOULD FAIL. Position: is_Send of a shared reference to a cell, spelled in ghost code. &UnsafeCell<u8> is not Send.
#![allow(dead_code)]
use std::cell::UnsafeCell;

/*@
lem ref_send<'a>()
    req true;
    ens is_Send(typeid(&'a std::cell::UnsafeCell<u8>)) == true;
{
    if is_Send(typeid(&'a std::cell::UnsafeCell<u8>)) {} else {}
}
@*/

fn main() {}
