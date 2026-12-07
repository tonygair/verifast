// Only a local is read between the borrow and the call. But the reference points to it, so this is undefined behavior in Stacked Borrows.
pub struct S(usize, usize);
pub trait Set {
    fn set(self, x: usize);
}
impl Set for &mut S {
    fn set(self, x: usize) {
        self.1 = x
    }
}
pub fn f(mut s: S) {
    let p = &raw mut s;
    unsafe { Set::set(&mut *p, s.0) }
}
fn main() {
    f(S(2, 3))
}
