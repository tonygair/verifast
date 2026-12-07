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
    unsafe {
        let r = &mut *p;
        r.set(s.0)
    }
}
fn main() {
    f(S(2, 3))
}
