#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f<A, B>(o: Option<usize>, k: &usize) -> Option<usize> {
    unsafe {
        o.map(|x| size_of::<A>() ^ *k ^ x)
    }
}

fn main() {}
