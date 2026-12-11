// SHOULD FAIL. Position: struct field of type (UnsafeCell<u32>, u8). S is not Sync in Rust.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct S { f: (UnsafeCell<u32>, u8) }

/*@
lem sync_fact()
    req true;
    ens is_Sync(typeid(S)) == true;
{
    if is_Sync(typeid(S)) {} else {}
}
@*/

fn main() {}
