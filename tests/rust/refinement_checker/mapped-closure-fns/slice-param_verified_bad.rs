// The argument is a reference to a type that is not Sized
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

unsafe fn f__VeriFast_closure(k: &u32, x: &[u32]) -> usize {
    unsafe { (*x).len() ^ *k as usize }
}

pub unsafe fn f(o: Option<&[u32]>, k: &u32) -> Option<usize> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
