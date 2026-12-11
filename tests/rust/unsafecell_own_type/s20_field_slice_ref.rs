// SHOULD FAIL. Source: G284 s04 (vf-batch-attacks/round9-split/s04_cell_slice_fact.rs, w_send). Position: field of type &[UnsafeCell<u8>].
// &[UnsafeCell<u8>] is not Send (UnsafeCell<u8> is not Sync), so neither is W.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<'a> { s: &'a [UnsafeCell<u8>] }

/*@
lem w_send<'a>()
    req true;
    ens is_Send(typeid(W<'a>)) == true;
{
    is_Send_slice_ref::<'a, u8>();
}
@*/

fn main() {}
