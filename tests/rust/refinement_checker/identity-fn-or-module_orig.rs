// SOUNDNESS (G329): the path of the fn in `f`'s body is also that of the module's fn.
pub fn f(x: u8) -> u8 {
    fn g(x: u8) -> u8 { x ^ 1 }
    g(x)
}
pub mod f {
    pub(crate) fn g(x: u8) -> u8 { x ^ 2 }
}
