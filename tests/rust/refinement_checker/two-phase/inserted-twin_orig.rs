// As inserted_orig.rs, but with indices that are not in the array.
pub unsafe fn f(p: *mut [u8; 4], ij: (usize, usize)) {
    unsafe { <[u8]>::swap(&mut *p, ij.0, ij.1) }
}
pub unsafe fn g(p: *mut [u8; 4]) {
    unsafe {
        let i = (*p)[0] as usize;
        <[u8]>::swap(&mut *p, i, 1)
    }
}
fn main() {
    let mut a = [2, 5, 6, 7];
    unsafe {
        f(&raw mut a, (0, 1));
        g(&raw mut a)
    }
}
