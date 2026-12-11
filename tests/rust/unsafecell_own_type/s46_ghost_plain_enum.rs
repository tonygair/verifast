// SHOULD FAIL. Source: general.rsspec is_plain_enum LIMIT. Position: is_plain_enum of UnsafeCell<E>, spelled in ghost code.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub enum E { A, B }

/*@
lem cell_plain()
    req true;
    ens is_plain_enum(typeid(std::cell::UnsafeCell<E>)) == true;
{
}
@*/

fn main() {}
