// The read of the local does not end the two-phase reborrow of r.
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
    unsafe {
        let r = &mut *p;
        r.set(s.0)
    }
}
fn main() {
    f(S(2, 3))
}
