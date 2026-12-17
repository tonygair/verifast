// The named fn has the generic parameters of the fn around the closure
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

unsafe fn f__VeriFast_closure<A, B>(k: &usize, x: usize) -> usize {
    size_of::<A>() ^ *k ^ x
}

pub unsafe fn f<A, B>(o: Option<usize>, k: &usize) -> Option<usize> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure::<A, B>(k, x)),
        }
    }
}

fn main() {}
