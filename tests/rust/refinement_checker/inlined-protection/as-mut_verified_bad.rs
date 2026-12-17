use std::ptr::NonNull;
pub unsafe fn f(s: *mut NonNull<usize>) -> u32 {
    unsafe {
        let m = &mut *s;
        let m = &mut *m;
        let n = *m;
        let _r = &mut *NonNull::as_ptr(n);
        7
    }
}
fn main() {}
