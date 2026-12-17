// G352: the closure's own write makes its result invalid. The named fn does the same, so the undefined behavior is kept.
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

unsafe fn f__VeriFast_closure<'b>(k: &u32, x: *mut u32) -> &'b u32 {
    unsafe {
        let y = *k;
        let r = &*x;
        *x = y;
        r
    }
}

pub unsafe fn f<'b>(o: Option<*mut u32>, k: &u32) -> Option<&'b u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
