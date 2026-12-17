#![allow(non_camel_case_types)]
pub fn f(x: u8) -> u8 {
    <u8 as f>::g(x)
}
pub trait f {
    fn g(x: u8) -> u8;
}
impl f for u8 {
    fn g(x: u8) -> u8 { x ^ 2 }
}
