// This is all that s is used for, and it is a parameter. But the two-phase reborrow does not end the pointer that the last call kept.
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
            s.set(kept, (**kept).0);
        }
    }
}
fn main() {
    let mut s = S(3);
    let mut kept = &raw mut s;
    unsafe { f(&mut S(2), &raw mut kept, 2) }
}
