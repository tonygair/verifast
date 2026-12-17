// The closure may never get to the read. The call still requires that the reference is valid.
pub unsafe fn f(p: *const u32, q: *mut u32, b: bool) -> Option<u32> {
    unsafe {
        let o = Some(&*p);
        *q = 40;
        o.map(move |x| { while b {} let y = *x; y })
    }
}
fn main() {}
