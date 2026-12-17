// The closure reads `*x` and ignores the result. The copy must do that too.
pub unsafe fn f(p: *const u32, q: *mut u32) -> Option<u32> {
    unsafe {
        let o = Some(&*p);
        *q = 40;
        match o { None => None, Some(_) => Some(7) }
    }
}
fn main() {}
