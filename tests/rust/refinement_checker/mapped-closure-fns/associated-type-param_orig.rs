#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub trait Tr {
    type A: Copy;
}

pub unsafe fn f<T: Tr>(o: Option<&T::A>, k: &u32) -> Option<u32> {
    unsafe {
        o.map(|x: &T::A| { let _a: T::A = *x; *k })
    }
}

fn main() {}
