// SHOULD FAIL. Source: G284 attack3 c04. Position: UnsafeCell spelled in ghost code, full path.
#![allow(dead_code)]
use std::cell::UnsafeCell;

/*@
lem direct()
    req true;
    ens is_Sync(typeid(std::cell::UnsafeCell<u8>)) == true;
{
}
@*/

fn main() {}
