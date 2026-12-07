// S is Unpin, but Stacked Borrows does not protect s while `f` runs, because of the PhantomPinned. main puts s in the array that it points to. So the read
// of s.1 ends the new reference: undefined behavior at the call.
use std::marker::PhantomPinned;
pub struct S(*mut [usize; 2], usize, PhantomPinned);
impl Unpin for S {}
pub unsafe fn f(s: &mut S) {
    unsafe { <[usize]>::swap(&mut *s.0, s.1, 0) }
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
