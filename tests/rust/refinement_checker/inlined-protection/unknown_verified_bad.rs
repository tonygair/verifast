// `T::g` can be any code, so it can write to what `k` points to.
pub trait Tr { fn g(x: u32) -> u32; }
pub fn f<T: Tr>(o: Option<u32>, k: &u32) -> Option<u32> {
    let k = &*k;
    match o { None => None, Some(x) => Some({ let y = *k; y ^ T::g(x) }) }
}
fn main() {}
