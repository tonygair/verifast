#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub trait Mk: Copy {
    fn mk() -> Self;
    fn get(self) -> u32;
}

pub unsafe fn f<T: Mk>(o: Option<u32>, g: fn()) -> Option<u32> {
    unsafe {
        let t = T::mk();
        g();
        o.map(move |x| t.get() ^ x)
    }
}

fn main() {}
