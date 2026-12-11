// SHOULD FAIL. Source: G284 attack3 c08. Position: a generic alias whose expansion puts the cell around its parameter.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }
pub type G<T> = W<UnsafeCell<T>>;

/*@
lem gen_alias()
    req true;
    ens is_Sync(typeid(G<u8>)) == true;
{
}
@*/

fn main() {}
