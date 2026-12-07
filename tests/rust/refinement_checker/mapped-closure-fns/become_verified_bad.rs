// d04 of round29-closurefn: the named fn ends with a tail call, which ends its protection of k
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]
#![feature(explicit_tail_calls)]
#![allow(incomplete_features)]


unsafe fn other(_: &u32, x: u32) -> u32 {
    x
}

unsafe fn f__VeriFast_closure(k: &u32, x: u32) -> u32 {
    if x == 0 {
        return *k;
    }
    unsafe { become other(k, x) }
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
