// SOUNDNESS (G284). An associated type can stand for an UnsafeCell, so S, M<X> and O are not Sync.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub trait Tr { type Out; }
pub struct X {}
impl Tr for X { type Out = UnsafeCell<u32>; }

pub struct S { v: <X as Tr>::Out }
pub struct M<T: Tr> { v: T::Out }
pub struct O { v: Option<<X as Tr>::Out> }

/*@
lem s_sync()
    req true;
    ens is_Sync(typeid(S)) == true; //~should_fail
{
    if is_Sync(typeid(S)) {} else {}
}

lem m_sync()
    req true;
    ens is_Sync(typeid(M<X>)) == true; //~should_fail
{
    if is_Sync(typeid(M<X>)) {} else {}
}

lem o_sync()
    req true;
    ens is_Sync(typeid(O)) == true; //~should_fail
{
    if is_Sync(typeid(O)) {} else {}
}
@*/

fn main() {}
