// The argument is a reference and the result a raw pointer
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

unsafe fn f__VeriFast_closure(k: &u32, x: &u32) -> *const u32 {
    unsafe { let _v = *k; x as *const u32 }
}

pub unsafe fn f(o: Option<&u32>, k: &u32) -> Option<*const u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
