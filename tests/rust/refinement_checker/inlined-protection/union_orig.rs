// Moving a `&mut` out of a union is not a write in MIR, but in Stacked Borrows it is like one.
pub union U<'a> { p: *mut u32, m: &'a mut u32 }
pub unsafe fn f(p: *mut u32) -> Option<u32> {
    let o = Some(unsafe { &*p });
    o.map(move |x| unsafe { let y = *x; let u = U { p }; let _m = u.m; y })
}
fn main() {}
