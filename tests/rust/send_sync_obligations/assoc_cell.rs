// SOUNDNESS (G284). An associated type can stand for an UnsafeCell, so S, M<X> and O are not Sync, and R is not Send.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub trait Tr { type Out; }
pub struct X {}
impl Tr for X { type Out = UnsafeCell<u32>; }
pub struct Y {}
impl Tr for Y { type Out = &'static UnsafeCell<u32>; }

pub struct S { v: <X as Tr>::Out }
pub struct M<T: Tr> { v: T::Out }
pub struct O { v: Option<<X as Tr>::Out> }
pub struct R { v: <Y as Tr>::Out }

// Here, the associated type is known, and there is no UnsafeCell in it.
pub struct W<T> { v: T }
pub struct Z<T> { v: T }
impl<T> Tr for Z<T> { type Out = W<T>; }
pub struct K<T> { v: <Z<T> as Tr>::Out }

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

lem r_send()
    req true;
    ens is_Send(typeid(R)) == true; //~should_fail
{
    if is_Send(typeid(R)) {} else {}
}

lem k_send<T>()
    req is_Send(typeid(K<T>)) == true;
    ens is_Send(typeid(W<T>)) == true;
{
}

lem k_sync<T>()
    req is_Sync(typeid(K<T>)) == true;
    ens is_Sync(typeid(W<T>)) == true;
{
}
@*/

fn main() {}
