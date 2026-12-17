// d01 of round29-closurefn: the captured value could be a reference. For None, only Option::map checks it.
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub trait Mk: Copy {
    fn mk() -> Self;
    fn get(self) -> u32;
}

unsafe fn f__VeriFast_closure<T: Mk>(t: T, x: u32) -> u32 {
    t.get() ^ x
}

pub unsafe fn f<T: Mk>(o: Option<u32>, g: fn()) -> Option<u32> {
    unsafe {
        let t = T::mk();
        g();
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(t, x)),
        }
    }
}

fn main() {}
