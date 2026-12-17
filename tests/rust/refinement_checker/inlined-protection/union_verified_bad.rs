pub union U<'a> { p: *mut u32, m: &'a mut u32 }
pub unsafe fn f(p: *mut u32) -> Option<u32> {
    let o = Some(unsafe { &*p });
    match o { None => None, Some(x) => Some(unsafe { let y = *x; let u = U { p }; let _m = u.m; y }) }
}
fn main() {}
