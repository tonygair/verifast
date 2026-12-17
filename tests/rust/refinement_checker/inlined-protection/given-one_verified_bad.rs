// `S::g` is given `s`, but not `k`. So it can write to what `k` points to.
pub trait Tr { fn g(&self) -> u32; }
pub fn f<S: Tr>(o: Option<usize>, s: &S, k: &S) -> Option<(u32, u32)> {
    let k = &*k;
    let s = &*s;
    match o { None => None, Some(_x) => Some((k.g(), s.g())) }
}
fn main() {}
