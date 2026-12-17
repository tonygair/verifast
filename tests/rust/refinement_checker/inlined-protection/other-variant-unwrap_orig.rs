// See other-variant_orig.rs.
pub unsafe fn f(p: *mut u32) -> u32 {
    unsafe {
        let o: Option<&mut u32> = Some(&mut *p);
        *p = 40;
        let _ = o.unwrap_or_else(|| loop {});
        7
    }
}
fn main() {}
