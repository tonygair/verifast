// SHOULD FAIL. Source: cell_genargs.rs bad_assoc_x. Position: associated type reached through a generic call, via_assoc::<X>
// with <X as Tr>::Out = UnsafeCell<u32> (not Sync).
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub trait Tr { type Out; }
pub struct X {}
impl Tr for X { type Out = UnsafeCell<u32>; }

unsafe fn via_assoc<T: Tr>()
//@ req is_Sync(typeid(<T as Tr>::Out)) == true;
//@ ens true;
{}

fn bad() { unsafe { via_assoc::<X>(); } }

fn main() {}
