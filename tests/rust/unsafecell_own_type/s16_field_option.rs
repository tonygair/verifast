// SHOULD FAIL. Source: send_sync_obligations/unsafe_cell.rs (OptionCell); G284 "Option<UnsafeCell<u32>> is taken for Option<u32>".
// Position: struct field of type Option<UnsafeCell<u32>>. S is not Sync in Rust.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct S { f: Option<UnsafeCell<u32>> }

/*@
lem sync_fact()
    req true;
    ens is_Sync(typeid(S)) == true;
{
    if is_Sync(typeid(S)) {} else {}
}
@*/

fn main() {}
