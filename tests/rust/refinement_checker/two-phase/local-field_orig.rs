// As local_orig.rs, but the reference is to another field than the one that is read.
pub struct S(usize, usize);
pub trait Set {
    fn set(self, x: usize);
}
impl Set for &mut usize {
    fn set(self, x: usize) {
        *self = x
    }
}
pub fn f(mut s: S) {
    let p = &raw mut s.1;
    unsafe { Set::set(&mut *p, s.0) }
}
fn main() {
    f(S(2, 3))
}
