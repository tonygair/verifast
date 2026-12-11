// SHOULD FAIL. Source: G284 attack3 c07. Position: a type alias for UnsafeCell<E> of a plain enum; is_Freeze (rustc: UnsafeCell<E> is not Freeze).
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub enum E { A, B }
pub type B = UnsafeCell<E>;

/*@
lem alias_freeze()
    req true;
    ens is_Freeze(typeid(B)) == true;
{
}
@*/

fn main() {}
