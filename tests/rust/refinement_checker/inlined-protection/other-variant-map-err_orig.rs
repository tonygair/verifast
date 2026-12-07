// See other-variant_orig.rs.
pub unsafe fn f(p: *mut u32) -> u32 {
    unsafe {
        let r: Result<&u32, u32> = Ok(&*p);
        *p = 40;
        let _ = r.map_err(|x| x);
        7
    }
}
fn main() {}
