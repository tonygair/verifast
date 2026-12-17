pub unsafe fn f(o: Option<u32>, p: *const u32) -> Option<bool> {
    unsafe {
        let r = &*p;
        let r = &*r;
        match o { None => None, Some(x) => Some({ let y = *r; char::is_digit('a', x ^ y) }) }
    }
}
fn main() {}
