// Result::map instead of Option::map
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

unsafe fn f__VeriFast_closure(k: &u32, x: u32) -> u32 {
    *k ^ x
}

pub unsafe fn f(o: Result<u32, u32>, k: &u32) -> Result<u32, u32> {
    unsafe {
        let k = &*k;
        match o {
            Ok(x) => Ok(f__VeriFast_closure(k, x)),
            Err(e) => Err(e),
        }
    }
}

fn main() {}
