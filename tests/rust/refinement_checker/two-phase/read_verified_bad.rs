// The borrow of the receiver of a method call is two-phase. So this is no undefined behavior.
pub struct S(u8);
pub trait Set {
    fn set(self, x: u8);
}
impl Set for &mut S {
    fn set(self, x: u8) {
        self.0 = x
    }
}
pub unsafe fn f(p: *mut S) {
    unsafe { (*p).set((*p).0 + 1) }
}
fn main() {
    let mut s = S(2);
    unsafe { f(&raw mut s) }
}
