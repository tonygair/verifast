// SOUNDNESS (G340): the path of the fn in `f`'s body is also that of the trait's fn.
#![allow(non_camel_case_types)]
pub fn f(x: u8) -> u8 {
    fn g<T>(x: u8) -> u8 { x ^ 1 }
    g::<u8>(x)
}
pub trait f {
    fn g(x: u8) -> u8;
}
impl f for u8 {
    fn g(x: u8) -> u8 { x ^ 2 }
}
