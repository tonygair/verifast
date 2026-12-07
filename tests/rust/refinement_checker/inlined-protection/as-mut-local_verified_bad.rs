use std::ptr::NonNull;
pub unsafe fn f() -> u32 {
    let mut x: NonNull<usize> = NonNull::dangling();
    let q = &raw mut x;
    unsafe {
        *q = NonNull::new_unchecked(q as *mut usize);
        let m = &mut x;
        let n = *m;
        let _r = &mut *NonNull::as_ptr(n);
    }
    7
}
fn main() { unsafe { f(); } }
