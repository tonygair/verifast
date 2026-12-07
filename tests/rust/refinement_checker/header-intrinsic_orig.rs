#![allow(warnings, internal_features)]
#![feature(intrinsics, rustc_attrs)]
pub fn f(a: u32, b: u32) -> u32 {
    #[rustc_intrinsic]
    const fn saturating_add<T: Copy>(a: T, b: T) -> T { a }
    saturating_add(a, b)
}
fn main() { println!("{}", f(1, 2)); }
