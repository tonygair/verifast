// The closure can panic before it reads `*x`. The call requires that `x` is valid, also then.
pub unsafe fn f(p: *const u32, q: *mut u32, k: u32) -> Option<u32> {
    let o = Some(unsafe { &*p });
    unsafe { *q = 40; }
    o.map(move |x| { let z = 7 / k; let y = *x; y ^ z })
}
fn main() {}
