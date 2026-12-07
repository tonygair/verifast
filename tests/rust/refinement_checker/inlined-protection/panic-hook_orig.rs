// The division can panic. Then the panic hook runs while `r` is protected, and it can be any code.
pub unsafe fn f(o: Option<u32>, p: *const u32) -> Option<u32> {
    unsafe {
        let r = &*p;
        o.map(|x| *r / x)
    }
}
fn main() {}
