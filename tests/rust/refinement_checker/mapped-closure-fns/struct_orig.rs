#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

#[derive(Clone, Copy)]
pub struct W<'a>(&'a u32, u32);

fn get(w: W) -> u32 {
    *w.0
}

pub unsafe fn f(o: Option<u32>, p: *mut u32) -> Option<u32> {
    unsafe {
        let w = W(&*p, 0);
        *p = 40;
        o.map(move |x| get(w) ^ x)
    }
}

fn main() {}
