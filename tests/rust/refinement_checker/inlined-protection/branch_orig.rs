// The closure reads `*x` in one branch only, so in the other one the reference can be invalid when the closure is called.
pub unsafe fn f(p: *const u32, q: *mut u32, b: bool) -> Option<u32> {
    unsafe {
        let o = Some(&*p);
        *q = 40;
        o.map(move |x| if b { *x } else { 7 })
    }
}
fn main() {}
