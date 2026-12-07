// The closures are given no references. But Result::map, map_err and unwrap_or_else are: a reference that can be invalid, in the other variant.
pub unsafe fn f(p: *mut u32) -> u32 {
    unsafe {
        let r: Result<u32, &mut u32> = Err(&mut *p);
        *p = 40;
        let _ = r.map(|x| x);
        7
    }
}
fn main() {}
