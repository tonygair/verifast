// SOUNDNESS (G284), must fail. An alias for UnsafeCell<u8> itself was u8 in ghost code, which is Sync.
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
