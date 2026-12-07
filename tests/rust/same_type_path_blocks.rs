// SOUNDNESS. As same_type_path.rs: two types named S in two blocks of one fn, a plain enum and an enum with a cell.
#![allow(dead_code)]
use std::cell::UnsafeCell;

unsafe fn needs<T>(_x: *const T)
//@ req is_plain_enum(typeid(T)) == true;
//@ ens true;
{}

unsafe fn blocks()
//@ req true;
//@ ens true;
{
    {
        enum S { A(u8), B }
        needs(8 as *const S);
    }
    {
        enum S { A(UnsafeCell<u8>), B } //~should_fail
        needs(8 as *const S);
    }
}

fn main() {}
