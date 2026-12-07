// Only locals that nothing points to are read between the two-phase reborrow and the call.
pub unsafe fn f(p: *mut [u8; 4], ij: (usize, usize)) {
    unsafe {
        let s: &mut [u8] = &mut *p;
        s.swap(ij.0, ij.1)
    }
}
pub unsafe fn g(p: *mut [u8; 4]) {
    unsafe {
        let i = (*p)[0] as usize;
        let s: &mut [u8] = &mut *p;
        s.swap(i, 1)
    }
}
fn main() {
    let mut a = [2, 5, 6, 7];
    unsafe {
        f(&raw mut a, (0, 1));
        g(&raw mut a)
    }
}
