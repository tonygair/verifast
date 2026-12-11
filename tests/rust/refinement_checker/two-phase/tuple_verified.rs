// There is one more ordinary reborrow. The two-phase one is the counterpart of the original's.
pub unsafe fn f<F: FnMut(&mut [u8])>(mut f: F, p: *mut [u8; 4]) {
    unsafe { f(&mut *&mut (&mut *p)[..]) }
}
fn main() {
    let mut a = [2, 5, 6, 7];
    unsafe { f(|s| s[0] = 1, &raw mut a) }
}
