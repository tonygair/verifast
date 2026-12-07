// `S::g` is given `s`, but not `k`. So it can write to what `k` points to.
pub trait Tr { fn g(&self) -> u32; }
pub fn f<S: Tr>(o: Option<usize>, s: &S, k: &S) -> Option<(u32, u32)> {
    o.map(|_x| (k.g(), s.g()))
}
fn main() {}
