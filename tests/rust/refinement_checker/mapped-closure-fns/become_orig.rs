#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]
#![feature(explicit_tail_calls)]
#![allow(incomplete_features)]


unsafe fn other(_: &u32, x: u32) -> u32 {
    x
}

pub unsafe fn f(o: Option<u32>, k: &u32) -> Option<u32> {
    unsafe {
        o.map(|x| {
            if x == 0 {
                return *k;
            }
            other(k, x)
        })
    }
}

fn main() {}
