pub unsafe fn f(o: Option<u32>, p: *const u32) -> Option<u32> {
    unsafe {
        let r = &*p;
        let r = &*r;
        match o { None => None, Some(x) => Some(*r / x) }
    }
}
fn main() {}
