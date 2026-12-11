// SOUNDNESS (G284). VeriFast does not tell UnsafeCell<T> apart from T, so a call with an UnsafeCell in its generic arguments would apply the
// callee's contract to another type: is_Sync(typeid(My<UnsafeCell<u8>>)) would be is_Sync(typeid(My<u8>)), which holds. Each bad_ fn below
// states something that is false in Rust. Such calls are refused, and so is the equality `<X as Tr>::Out == UnsafeCell<u32>`.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct My<T> { pub x: T }
pub struct Plain { pub x: u8 }
pub trait Tr { type Out; }
pub struct X {}
impl Tr for X { type Out = UnsafeCell<u32>; }
pub struct Y {}
impl Tr for Y { type Out = u32; }

unsafe fn needs_sync<S>()
//@ req is_Sync(typeid(S)) == true;
//@ ens true;
{}

unsafe fn needs_send<S>()
//@ req is_Send(typeid(S)) == true;
//@ ens true;
{}

unsafe fn via_assoc<T: Tr>()
//@ req is_Sync(typeid(<T as Tr>::Out)) == true;
//@ ens true;
{ needs_sync::<T::Out>(); }

unsafe fn via_my<T>()
//@ req is_Sync(typeid(My<T>)) == true;
//@ ens true;
{ needs_sync::<My<T>>(); }

unsafe fn via_param<T>()
//@ req is_Sync(typeid(T)) == true;
//@ ens true;
{ needs_sync::<T>(); }

/*@

// The equality for X's Out is not registered, so nothing is known about it.
lem assoc_x_sync()
    req true;
    ens is_Sync(typeid(<X as Tr>::Out)) == true; //~should_fail
{
    if is_Sync(typeid(<X as Tr>::Out)) {} else {}
}

lem assoc_y_sync()
    req true;
    ens is_Sync(typeid(<Y as Tr>::Out)) == true;
{
}

@*/

fn ok_plain() { unsafe { needs_sync::<Plain>(); } }
fn ok_my() { unsafe { needs_sync::<My<u8>>(); } }
fn ok_u8() { unsafe { needs_sync::<u8>(); } }
fn ok_assoc_y() { unsafe { via_assoc::<Y>(); } }
fn ok_via_my() { unsafe { via_my::<u8>(); } }
fn ok_via_param() { unsafe { via_param::<My<Plain>>(); } }

fn bad_my_cell() { unsafe { needs_sync::<My<UnsafeCell<u8>>>(); } } //~should_fail
fn bad_cell() { unsafe { needs_sync::<UnsafeCell<u8>>(); } } //~should_fail
fn bad_tuple() { unsafe { needs_sync::<(UnsafeCell<u8>, u8)>(); } } //~should_fail
fn bad_array() { unsafe { needs_sync::<[UnsafeCell<u8>; 2]>(); } } //~should_fail
fn bad_option() { unsafe { needs_sync::<Option<UnsafeCell<u8>>>(); } } //~should_fail
fn bad_ref_send() { unsafe { needs_send::<&UnsafeCell<u8>>(); } } //~should_fail
fn bad_assoc_x() { unsafe { via_assoc::<X>(); } } //~should_fail
fn bad_assoc_direct() { unsafe { needs_sync::<<X as Tr>::Out>(); } } //~should_fail
fn bad_via_my() { unsafe { via_my::<UnsafeCell<u8>>(); } } //~should_fail
fn bad_via_param() { unsafe { via_param::<My<UnsafeCell<u8>>>(); } } //~should_fail
fn bad_nested() { unsafe { via_param::<My<My<*const UnsafeCell<u8>>>>(); } } //~should_fail

fn main() {}
