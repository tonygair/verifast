// The closure is created right before a call, but not that of Option::map. When Option::map is called, the capture is not valid any more.
pub fn id<F>(f: F) -> F { f }
pub unsafe fn f(o: Option<u32>, p: *mut u32) -> Option<u32> {
    unsafe {
        let r = &*p;
        let g = id(|x: u32| *r ^ x);
        *p = 40;
        o.map(g)
    }
}
fn main() {}
