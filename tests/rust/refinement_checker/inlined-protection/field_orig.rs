// A reference in a private field of the parameter is protected too.
pub struct S<'a> { r: &'a mut u32 }
pub unsafe fn f(o: Option<(S<'_>, u8)>, q: *mut u32) -> Option<u8> {
    o.map(move |x| unsafe { *q = 2; x.1 })
}
fn main() {}
