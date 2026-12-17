pub fn f(x: u8) -> u8 {
    f::g(x)
}
pub mod f {
    pub(crate) fn g(x: u8) -> u8 { x ^ 2 }
}
