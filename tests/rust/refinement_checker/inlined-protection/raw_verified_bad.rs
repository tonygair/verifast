// `x` is protected until the closure returns, so this has undefined behavior if `q` points to the same memory. Written out, it does not.
pub unsafe fn f(o: Option<&mut u32>, q: *mut u32) -> Option<()> {
    match o { None => None, Some(x) => Some(unsafe { *x = 1; *q = 2; }) }
}
fn main() {}
