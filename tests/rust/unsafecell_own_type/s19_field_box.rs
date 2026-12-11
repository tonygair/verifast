// SHOULD FAIL. Position: struct field of type Box<UnsafeCell<u32>>. S is not Sync in Rust.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct S { f: Box<UnsafeCell<u32>> }

/*@
lem sync_fact()
    req true;
    ens is_Sync(typeid(S)) == true;
{
    if is_Sync(typeid(S)) {} else {}
}
@*/

fn main() {}
