// The read through p ends r, and q with it: undefined behavior in Stacked Borrows.
#![feature(core_intrinsics)]
#![allow(internal_features)]
pub unsafe fn f(p: *mut u8) -> u8 {
    unsafe {
        let r = &mut *p;
        let q: *mut u8 = std::intrinsics::transmute(r);
        let x = *p;
        *q = 1;
        x
    }
}
fn main() {
    unsafe { f(&mut 2) };
}
