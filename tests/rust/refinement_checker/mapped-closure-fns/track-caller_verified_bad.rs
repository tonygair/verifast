// d08 of round29-closurefn: the result depends on the line of the call
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

#[track_caller]
fn line() -> u32 {
    std::panic::Location::caller().line()
}

unsafe fn f__VeriFast_closure(k: &u32, x: u32) -> u32 {
    line() ^ *k ^ x
}

pub unsafe fn f(o: Option<u32>, k: &u32) -> Option<u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
