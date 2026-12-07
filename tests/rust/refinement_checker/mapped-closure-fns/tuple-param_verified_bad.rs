// There is a reference in the argument
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

unsafe fn f__VeriFast_closure(k: &u32, x: (&u32, u32)) -> u32 {
    unsafe { *x.0 ^ x.1 ^ *k }
}

pub unsafe fn f(o: Option<(&u32, u32)>, k: &u32) -> Option<u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
