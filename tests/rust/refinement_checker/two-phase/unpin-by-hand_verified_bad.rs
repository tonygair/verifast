// The read does not end the two-phase borrow.
use std::marker::PhantomPinned;
pub struct S(*mut [usize; 2], usize, PhantomPinned);
impl Unpin for S {}
pub unsafe fn f(s: &mut S) {
    unsafe {
        let a: &mut [usize] = &mut *s.0;
        a.swap(s.1, 0)
    }
}
fn main() {
    let mut a = [0usize; 2];
    let p = &raw mut a;
    let s = p as *mut S;
    unsafe {
        s.write(S(p, 1, PhantomPinned));
        f(&mut *s);
    }
}
