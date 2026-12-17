// SOUNDNESS. Two types with the same path: the struct `f::S` in the module f, and the enum `f::S` inside the fn f. VeriFast knows a type by its path, so the
// struct would get the facts about the enum, such as is_plain_enum.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub mod f {
    pub struct S { pub c: super::UnsafeCell<u8> }
}

pub fn f() {
    enum S { A(u8), B } //~should_fail
    let _x = S::A(1);
}

unsafe fn needs<T>(_x: *const T)
//@ req is_plain_enum(typeid(T)) == true;
//@ ens true;
{}

unsafe fn of_struct(x: *const f::S)
//@ req true;
//@ ens true;
{
    needs(x);
}

fn main() {}
