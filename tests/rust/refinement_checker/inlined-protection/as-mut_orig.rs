// If `*s` points to itself, as_mut makes a mutable reference to it while its own `&mut self` is protected. In Stacked Borrows, that is undefined
// behavior here, but not in the verified version.
use std::ptr::NonNull;
pub unsafe fn f(s: *mut NonNull<usize>) -> u32 {
    unsafe {
        let m = &mut *s;
        let _r = NonNull::as_mut(m);
        7
    }
}
fn main() {}
