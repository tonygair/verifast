pub fn f<const M: usize, const N: usize>() -> usize { N }
pub fn g<const B: bool>(x: usize) -> usize { if B { 0 } else { x } }
pub fn h<const N: usize>(a: &[u8; N], i: usize) -> bool { i < N }
fn main() {}
