// The two-phase borrow does not end x.
pub struct S(u8);
pub trait Set {
    fn set(self, x: u8);
}
impl Set for &mut S {
    fn set(self, x: u8) {
        self.0 = x
    }
}
pub fn f(p: &mut S) {
    unsafe {
        let x = &raw mut *p;
        (*p).set(1);
        (*x).0 = 2;
    }
}
fn main() {
    f(&mut S(2))
}
