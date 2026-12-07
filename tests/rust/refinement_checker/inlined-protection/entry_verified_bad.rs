// The call requires that the reference is valid, although the closure does not use it. The write through `q` can have made it invalid.
pub unsafe fn f(p: *const u32, q: *mut u32) -> Option<u32> {
    unsafe {
        let o = Some(&*p);
        *q = 40;
        match o { None => None, Some(_) => Some(7) }
    }
}
fn main() {}
