// The result is a mutable reference
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

unsafe fn f__VeriFast_closure<'b>(k: &u32, x: *mut u32) -> &'b mut u32 {
    unsafe {
        *x = *k;
        &mut *x
    }
}

pub unsafe fn f<'b>(o: Option<*mut u32>, k: &u32) -> Option<&'b mut u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
