// SHOULD FAIL. Position: typeid equality of the pair, spelled in ghost code. After stage 3 the two typeids differ.
#![allow(dead_code)]
use std::cell::UnsafeCell;

/*@
lem same()
    req true;
    ens typeid(std::cell::UnsafeCell<u8>) == typeid(u8);
{
}
@*/

fn main() {}
