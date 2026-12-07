// An ordinary `&mut`, then a read through p, then the call. Undefined behavior in Stacked Borrows: the read ends the new reference.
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
    unsafe { Set::set(&mut *p, (*p).0 + 1) }
}
fn main() {
    let mut s = S(2);
    unsafe { f(&raw mut s) }
}
