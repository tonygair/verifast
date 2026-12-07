#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f<'b>(o: Option<*mut u32>, k: &u32) -> Option<&'b mut u32> {
    unsafe {
        o.map(|x| {
            *x = *k;
            &mut *x
        })
    }
}

fn main() {}
