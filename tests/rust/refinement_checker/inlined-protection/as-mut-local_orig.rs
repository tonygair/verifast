// As as-mut, but with a local. Its address is also taken elsewhere, so it can point to itself, and the call is not inlined. (In Stacked Borrows, the
// verified version has undefined behavior, too, because `&mut x` makes `q` invalid. The checker does not rely on that.)
use std::ptr::NonNull;
pub unsafe fn f() -> u32 {
    let mut x: NonNull<usize> = NonNull::dangling();
    let q = &raw mut x;
    unsafe {
        *q = NonNull::new_unchecked(q as *mut usize);
        let _r = x.as_mut();
    }
    7
}
fn main() { unsafe { f(); } }
