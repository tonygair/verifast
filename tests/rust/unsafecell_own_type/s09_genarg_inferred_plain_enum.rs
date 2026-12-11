// SHOULD FAIL. Source: tests/rust/freeze_enum.rs unsafe_cell_of_part (general.rsspec is_plain_enum LIMIT). Position: generic argument
// inferred from a raw pointer argument: T = UnsafeCell<E>, which rustc does not call Freeze, so it must not have is_plain_enum.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub enum E { A, B }

unsafe fn needs_plain_enum<T>(_x: *const T)
//@ req is_plain_enum(typeid(T)) == true;
//@ ens true;
{}

unsafe fn bad(x: *const UnsafeCell<E>)
//@ req true;
//@ ens true;
{
    needs_plain_enum(x);
}

fn main() {}
