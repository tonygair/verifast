// G375: not two items with the same path. The same name in different modules or impls, a type and a fn with one name, constructors, several paths to one item,
// `const _`, and two fns in two blocks, which VeriFast gives different names.
#![allow(dead_code, non_camel_case_types)]
pub mod a {
    pub struct S { pub x: u8 }
    pub use self::S as R;
    pub enum E { A(u8), B { x: u8 }, C }
}
pub mod b {
    pub struct S { pub x: u64 }
    pub use crate::a::*;
}

pub struct both { x: u8 }
pub unsafe fn both()
//@ req true;
//@ ens true;
{}

pub struct Pair(pub u8, pub u8);
pub struct Unit;
const _: () = ();
const _: () = ();

pub struct W<T> { x: T }
impl W<u8> {
    pub const K: u8 = 1;
    pub unsafe fn g() -> u8
    //@ req true;
    //@ ens result == 1;
    { 1 }
}
impl W<u16> {
    pub const K: u8 = 2;
    pub unsafe fn g() -> u8
    //@ req true;
    //@ ens result == 2;
    { 2 }
}

unsafe fn uses()
//@ req true;
//@ ens true;
{
    let _r = a::R { x: 1 };
    let _s = b::S { x: 1000 };
    let _pair = Pair(1, 2);
    let _unit = Unit;
    let e = b::E::A(1);
    match e { a::E::A(_) => {} a::E::B { .. } => {} a::E::C => {} }
    both();
    let x = W::<u8>::g();
    let y = W::<u16>::g();
    //@ assert x == 1 && y == 2;
}

fn nested() {
    { fn g() {} g(); }
    { fn g() {} g(); }
}

fn main() {}
