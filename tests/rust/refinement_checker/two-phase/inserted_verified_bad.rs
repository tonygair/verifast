// The call is given a two-phase reborrow of s, which the read does not end.
pub unsafe fn f(p: *mut [u8; 4]) {
    unsafe {
        let s: &mut [u8] = &mut *p;
        s.swap((*p)[0] as usize, 1)
    }
}
fn main() {
    let mut a = [2, 5, 6, 7];
    unsafe { f(&raw mut a) }
}
