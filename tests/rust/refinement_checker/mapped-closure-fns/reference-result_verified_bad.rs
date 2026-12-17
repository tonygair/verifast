// The argument is a reference, and so is the result (see G352)
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

unsafe fn f__VeriFast_closure<'a>(k: &u32, x: &'a u32) -> &'a u32 {
    unsafe { let _v = *k; x }
}

pub unsafe fn f<'a>(o: Option<&'a u32>, k: &u32) -> Option<&'a u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
