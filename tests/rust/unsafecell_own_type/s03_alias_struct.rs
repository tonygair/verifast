// SHOULD FAIL. Source: G284 attack3 c02. Position: a type alias naming a struct with a cell argument.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }
pub type A = W<UnsafeCell<u8>>;

/*@
lem alias_fact()
    req true;
    ens is_Sync(typeid(A)) == true;
{
}
@*/

fn main() {}
