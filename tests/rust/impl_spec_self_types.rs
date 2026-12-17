// An impl fn's explicit spec is checked against the spec it inherits from the trait fn, whatever the impl's self type is, not
// only if it is a struct. Generic code relies on the trait fn's spec: each `Bad..` impl below returns 0 where its trait
// promises 1, so accepting it would let `generic::<..>` prove that 0 == 1. (impl_spec_self_types_ok.rs: impls that keep the
// promise.)

pub enum E {}
pub enum G<T> { A(T), B }
pub struct S { x: u8 }
pub type AliasS = S;
pub type AliasE = E;

pub unsafe trait BadEnum {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl BadEnum for E {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadGenericEnum {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl<T> BadGenericEnum for G<T> {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadAliasStruct {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl BadAliasStruct for AliasS {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadAliasEnum {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl BadAliasEnum for AliasE {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadInt {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl BadInt for u8 {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadBool {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl BadBool for bool {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadRef {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl<'a> BadRef for &'a u16 {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadRefMut {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl<'a> BadRefMut for &'a mut u16 {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadRawPtr {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl BadRawPtr for *mut u8 {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadArray {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl BadArray for [u8; 4] {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadConstArray {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl<const N: usize> BadConstArray for [u8; N] {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadSlice {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl BadSlice for [u8] {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadStr {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl BadStr for str {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadTuple {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl BadTuple for (u8, u16) {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait BadBlanket {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl<T> BadBlanket for T {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

unsafe fn generic<T: BadEnum>() -> usize
//@ req true;
//@ ens result == 1;
{
    T::one()
}

// In a module, with a `&self` receiver and a spec that mentions Self's value.
pub mod m {
    pub enum Color { Red, Green }

    pub unsafe trait BadSelf {
        unsafe fn one(&mut self) -> usize;
        //@ req *self |-> ?v;
        //@ ens *self |-> v &*& result == 1; //~should_fail
    }
    unsafe impl BadSelf for Color {
        unsafe fn one(&mut self) -> usize
        //@ req *self |-> ?v;
        //@ ens *self |-> v &*& result == 0;
        { 0 }
    }
}

fn main() {}
