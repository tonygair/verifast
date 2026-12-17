pub fn f<const K: usize, const L: usize>() -> usize { let r = L; r }
pub fn g<const B: bool>(x: usize) -> usize { let b = B; if b { x } else { 0 } }
pub fn h<const N: usize>(a: &[u8; N], i: usize) -> bool { let n = N; i < n }
fn main() {}
