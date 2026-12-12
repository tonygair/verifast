// Which types get is_plain_enum? `needs` asks for it. What freeze_enum.rs has already is left out.
#![allow(dead_code)]
use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::mem::{ManuallyDrop, MaybeUninit};
use std::ptr::NonNull;

pub enum E { A(u8), B }
pub trait Tr { type Out; }
impl Tr for u8 { type Out = UnsafeCell<u8>; }
impl Tr for u16 { type Out = u32; }

pub enum AssocCell { A(<u8 as Tr>::Out) }
pub enum AssocInt { A(<u16 as Tr>::Out) }
pub enum Phantom { A(PhantomData<UnsafeCell<u8>>) }
pub enum Nested { A(E) }
pub enum Wrapped { A(ManuallyDrop<u8>) }
pub enum Non { A(NonNull<u8>) }
pub enum Opt { A(Option<u8>) }
pub enum RecPtr { A(*mut RecPtr), B }
#[repr(transparent)]
pub struct TransStruct { e: E }
#[repr(transparent)]
pub enum TransEnum { A(UnsafeCell<u8>) }

unsafe fn needs<T>(_x: *const T)
//@ req is_plain_enum(typeid(T)) == true;
//@ ens true;
{}

// CONTROL: plain enums, also a recursive one through a raw pointer, and the two wrappers that VeriFast erases.
unsafe fn have_it(a: *const E, b: *const RecPtr, c: *const UnsafeCell<E>, d: *const ManuallyDrop<E>)
//@ req true;
//@ ens true;
{
    needs(a);
    needs(b);
    needs(d);
    needs(c); //~should_fail (UnsafeCell<E> has a typeid of its own and is not a plain enum: G266 stages 3 and 4)
}

unsafe fn assoc_cell(x: *const AssocCell)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn phantom(x: *const Phantom)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn nested(x: *const Nested)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn wrapped(x: *const Wrapped)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn non(x: *const Non)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn opt(x: *const Opt)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn trans_struct(x: *const TransStruct)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn trans_enum(x: *const TransEnum)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
// Enums of another crate, and types built from E.
unsafe fn std_enum(x: *const Option<u8>)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn std_ordering(x: *const std::cmp::Ordering)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn option_of_e(x: *const Option<E>)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn maybe_uninit(x: *const MaybeUninit<E>)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn array_of_e(x: *const [E; 1])
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn tuple_of_e(x: *const (E, u8))
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn ref_to_e<'a>(x: *const &'a E)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}
unsafe fn any<T>(x: *const T)
//@ req true;
//@ ens true;
{
    needs(x); //~should_fail
}

fn main() {}
