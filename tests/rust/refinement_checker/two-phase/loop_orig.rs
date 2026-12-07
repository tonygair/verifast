// In the second round, the borrow ends the pointer that the call in the first round kept. So the read through it is undefined behavior in Stacked Borrows.
pub struct S(u8);
pub trait Set {
    fn set(self, kept: *mut *mut S, x: u8);
}
impl Set for &mut S {
    fn set(self, kept: *mut *mut S, x: u8) {
        self.0 = x;
        unsafe { *kept = self }
    }
}
pub unsafe fn f(s: &mut S, kept: *mut *mut S, mut n: u8) {
    unsafe {
        while n > 0 {
            n -= 1;
            Set::set(&mut *s, kept, (**kept).0);
        }
    }
}
fn main() {
    let mut s = S(3);
    let mut kept = &raw mut s;
    unsafe { f(&mut S(2), &raw mut kept, 2) }
}
