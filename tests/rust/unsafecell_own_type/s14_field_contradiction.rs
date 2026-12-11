// SHOULD FAIL. Source: G284 p1/b1_sync_contradiction.rs (vf-batch-attacks/round6-g272-scaled). Position: struct field.
// One generated fact says is_Sync(C) is false; the erased field u32 says it is true: false follows.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct C { v: UnsafeCell<u32> }

/*@
lem boom()
    req true;
    ens false;
{
    if is_Sync(typeid(C)) {} else {}
}
@*/

fn main() {}
