pub fn f<const N: usize, const M: usize>() -> usize { let r = N; r }
pub fn g<const B: bool>(x: usize) -> usize { if B { x } else { 0 } }
pub fn h<const N: usize>(a: &[u8; N], i: usize) -> bool { i < N }
fn main() {}
