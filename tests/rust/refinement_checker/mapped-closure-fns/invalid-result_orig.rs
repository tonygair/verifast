#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f<'b>(o: Option<*mut u32>, k: &u32) -> Option<&'b u32> {
    unsafe {
        o.map(|x| {
            let y = *k;
            let r = &*x;
            *x = y;
            r
        })
    }
}

fn main() {}
