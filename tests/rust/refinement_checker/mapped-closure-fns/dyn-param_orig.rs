#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub trait Tr {
    fn get(&self) -> u32;
}

pub unsafe fn f(o: Option<&dyn Tr>, k: &u32) -> Option<u32> {
    unsafe {
        o.map(|x: &dyn Tr| (*x).get() ^ *k)
    }
}

fn main() {}
