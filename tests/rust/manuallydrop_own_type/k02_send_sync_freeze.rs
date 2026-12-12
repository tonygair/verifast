// CONTROL, must verify (with the facts of ManuallyDrop<T>: Send, Sync and Freeze exactly when T is). In Rust, ManuallyDrop<T> is
// Send, Sync and Freeze exactly when T is.
#![allow(dead_code)]
use std::mem::ManuallyDrop;

unsafe fn needs_send<S>()
//@ req is_Send(typeid(S)) == true;
//@ ens true;
{}

unsafe fn needs_sync<S>()
//@ req is_Sync(typeid(S)) == true;
//@ ens true;
{}

unsafe fn needs_freeze<S>()
//@ req is_Freeze(typeid(S)) == true;
//@ ens true;
{}

unsafe fn ok<T>()
//@ req is_Send(typeid(T)) == true &*& is_Sync(typeid(T)) == true &*& is_Freeze(typeid(T)) == true;
//@ ens true;
{
    needs_send::<ManuallyDrop<T>>();
    needs_sync::<ManuallyDrop<T>>();
    needs_freeze::<ManuallyDrop<T>>();
}

fn main() {}
