// SHOULD FAIL. Source: send_sync_obligations/unsafe_cell.rs (H). Position: struct field whose type is a generic struct at a cell, G<UnsafeCell<u32>>.
// S is not Sync in Rust.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct G<T> { v: T }
pub struct S { f: G<UnsafeCell<u32>> }

/*@
lem sync_fact()
    req true;
    ens is_Sync(typeid(S)) == true;
{
    if is_Sync(typeid(G<u32>)) {} else {}
    if is_Sync(typeid(S)) {} else {}
}
@*/

fn main() {}
