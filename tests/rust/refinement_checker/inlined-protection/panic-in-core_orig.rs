// `is_digit` is safe and is given only numbers, but it panics if the radix is above 36. See panic-hook_orig.rs.
pub unsafe fn f(o: Option<u32>, p: *const u32) -> Option<bool> {
    unsafe {
        let r = &*p;
        o.map(|x| { let y = *r; char::is_digit('a', x ^ y) })
    }
}
fn main() {}
