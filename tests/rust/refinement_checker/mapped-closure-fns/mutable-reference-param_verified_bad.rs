// The argument is a mutable reference
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

unsafe fn f__VeriFast_closure(k: &u32, x: &mut u32) -> u32 {
    unsafe { *x ^ *k }
}

pub unsafe fn f(o: Option<&mut u32>, k: &u32) -> Option<u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
