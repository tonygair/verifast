// SHOULD FAIL. Position: ghost code: ManuallyDrop<u8> and u8 have different typeids (Rust: different types; e.g. different trait impls).
#![allow(dead_code)]
use std::mem::ManuallyDrop;

pub fn mk(x: u8) -> ManuallyDrop<u8> { ManuallyDrop::new(x) }

/*@
lem md_eq()
    req true;
    ens typeid(std::mem::ManuallyDrop<u8>) == typeid(u8);
{
}
@*/

fn main() {}
