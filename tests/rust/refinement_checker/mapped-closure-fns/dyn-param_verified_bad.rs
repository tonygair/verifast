// The argument is a reference to a type that is not Sized
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub trait Tr {
    fn get(&self) -> u32;
}

unsafe fn f__VeriFast_closure(k: &u32, x: &dyn Tr) -> u32 {
    unsafe { (*x).get() ^ *k }
}

pub unsafe fn f(o: Option<&dyn Tr>, k: &u32) -> Option<u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
