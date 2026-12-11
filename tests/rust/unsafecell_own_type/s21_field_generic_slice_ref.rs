// SHOULD FAIL. Source: G284 s04 (v_send). Position: generic argument of a field's type, G<'a, UnsafeCell<u8>> holding a &'a [T].
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct G<'a, T> { s: &'a [T] }
pub struct V<'a> { g: G<'a, UnsafeCell<u8>> }

/*@
lem v_send<'a>()
    req true;
    ens is_Send(typeid(V<'a>)) == true;
{
    is_Send_slice_ref::<'a, u8>();
}
@*/

fn main() {}
