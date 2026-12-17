#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f<'a>(o: Option<&'a u32>, k: &u32) -> Option<&'a u32> {
    unsafe {
        o.map(|x: &'a u32| { let _v = *k; x })
    }
}

fn main() {}
