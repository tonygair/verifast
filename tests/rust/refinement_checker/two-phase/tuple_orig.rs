// An argument of a closure is a two-phase reborrow that is put in a tuple first.
pub unsafe fn f<F: FnMut(&mut [u8])>(mut f: F, p: *mut [u8; 4]) {
    unsafe { f(&mut (&mut *p)[..]) }
}
fn main() {
    let mut a = [2, 5, 6, 7];
    unsafe { f(|s| s[0] = 1, &raw mut a) }
}
