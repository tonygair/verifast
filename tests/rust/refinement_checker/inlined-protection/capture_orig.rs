// The same for a capture: it is borrowed when the closure is created, and that is before the write.
pub struct P { a: u32 }
impl P { fn half(&self) -> u32 { self.a / 2 } }
pub unsafe fn f(o: Option<usize>, p: *const P, q: *mut u32) -> Option<(u32, usize)> {
    unsafe {
        let r = &*p;
        let g = |x| (r.half(), x);
        *q = 40;
        o.map(g)
    }
}
fn main() {}
