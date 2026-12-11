// SHOULD FAIL. Source: G284 attack3 c02. Position: a type alias for the bare cell.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub type B = UnsafeCell<u8>;

/*@
lem alias_fact()
    req true;
    ens is_Sync(typeid(B)) == true;
{
}
@*/

fn main() {}
