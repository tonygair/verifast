// Nothing is between the borrow and the call. But the borrow ends x, which is made from p too, so the last line is undefined behavior in Stacked Borrows.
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
        Set::set(&mut *p, 1);
        (*x).0 = 2;
    }
}
fn main() {
    f(&mut S(2))
}
