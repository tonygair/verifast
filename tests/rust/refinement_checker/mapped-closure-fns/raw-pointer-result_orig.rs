#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f(o: Option<&u32>, k: &u32) -> Option<*const u32> {
    unsafe {
        o.map(|x: &u32| { let _v = *k; x as *const u32 })
    }
}

fn main() {}
