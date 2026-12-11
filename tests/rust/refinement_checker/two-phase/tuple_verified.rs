// There is one more ordinary reborrow. The two-phase one is the counterpart of the original's.
// This honest copy is refused: the original's two-phase borrow is paired with the ordinary one, and then the two-phase reborrow is one that the
// original does not have. Pairing it with the later one accepted twice-reborrowed_verified_bad.rs too (G404).
pub unsafe fn f<F: FnMut(&mut [u8])>(mut f: F, p: *mut [u8; 4]) {
    unsafe { f(&mut *&mut (&mut *p)[..]) }
}
fn main() {
    let mut a = [2, 5, 6, 7];
    unsafe { f(|s| s[0] = 1, &raw mut a) }
}
