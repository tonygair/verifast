#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

#[track_caller]
fn line() -> u32 {
    std::panic::Location::caller().line()
}

pub unsafe fn f(o: Option<u32>, k: &u32) -> Option<u32> {
    unsafe {
        o.map(|x| line() ^ *k ^ x)
    }
}

fn main() {}
