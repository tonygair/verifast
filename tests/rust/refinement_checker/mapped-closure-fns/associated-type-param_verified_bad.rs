// What T::A is depends on the bounds
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub trait Tr {
    type A: Copy;
}

unsafe fn f__VeriFast_closure<T: Tr>(k: &u32, x: &T::A) -> u32 {
    unsafe { let _a: T::A = *x; *k }
}

pub unsafe fn f<T: Tr>(o: Option<&T::A>, k: &u32) -> Option<u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure::<T>(k, x)),
        }
    }
}

fn main() {}
