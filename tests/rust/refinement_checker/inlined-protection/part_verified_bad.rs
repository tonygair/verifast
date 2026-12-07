// The closure reads only a part of what `x` points to. The write can have made the reference invalid for the other part.
pub unsafe fn f(p: *const (u32, u32), q: *mut u32) -> Option<u32> {
    unsafe {
        let o = Some(&*p);
        *q = 40;
        match o { None => None, Some(x) => Some(x.0) }
    }
}
fn main() {}
