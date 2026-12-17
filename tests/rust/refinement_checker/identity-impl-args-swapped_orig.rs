// SOUNDNESS (G321): x is an Option of the type of a in one crate, and of b in the other. rustc calls both of these types `impl Tr`.
pub trait Tr {}
pub fn f(a: impl Tr, b: impl Tr) -> usize {
    let x = None;
    return std::mem::size_of_val(&x);
    let _ = [x, Some(a)];
}
fn main() {}
