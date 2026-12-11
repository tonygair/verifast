// SHOULD FAIL. Source: G284 attack3 c05. Position: UnsafeCell spelled in ghost code, short name.
#![allow(dead_code)]
use std::cell::UnsafeCell;

/*@
lem direct()
    req true;
    ens is_Sync(typeid(UnsafeCell<u8>)) == true;
{
}
@*/

fn main() {}
