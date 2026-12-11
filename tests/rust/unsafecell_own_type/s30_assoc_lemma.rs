// SHOULD FAIL. Source: cell_genargs.rs assoc_x_sync. Position: associated type that stands for a cell, <X as Tr>::Out = UnsafeCell<u32>.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub trait Tr { type Out; }
pub struct X {}
impl Tr for X { type Out = UnsafeCell<u32>; }

/*@
lem assoc_x_sync()
    req true;
    ens is_Sync(typeid(<X as Tr>::Out)) == true;
{
    if is_Sync(typeid(<X as Tr>::Out)) {} else {}
}
@*/

fn main() {}
