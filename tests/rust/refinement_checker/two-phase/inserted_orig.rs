// The reference itself is given to the call, and the read through p before it ends the reference: undefined behavior in Stacked Borrows.
pub unsafe fn f(p: *mut [u8; 4]) {
    unsafe { <[u8]>::swap(&mut *p, (*p)[0] as usize, 1) }
}
fn main() {
    let mut a = [2, 5, 6, 7];
    unsafe { f(&raw mut a) }
}
