// b06 of round29-closurefn: the captured struct contains a reference
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

#[derive(Clone, Copy)]
pub struct W<'a>(&'a u32, u32);

fn get(w: W) -> u32 {
    *w.0
}

unsafe fn f__VeriFast_closure(w: W, x: u32) -> u32 {
    get(w) ^ x
}

pub unsafe fn f(o: Option<u32>, p: *mut u32) -> Option<u32> {
    unsafe {
        let w = W(&*p, 0);
        *p = 40;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(w, x)),
        }
    }
}

fn main() {}
