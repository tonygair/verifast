// With the type written out, the argument is a two-phase reborrow of r. This is undefined behavior too, at least in Miri, but the checker does not count on
// an intrinsic to make its own reference from its argument.
#![feature(core_intrinsics)]
#![allow(internal_features)]
pub unsafe fn f(p: *mut u8) -> u8 {
    unsafe {
        let r = &mut *p;
        let q: *mut u8 = std::intrinsics::transmute::<&mut u8, _>(r);
        let x = *p;
        *q = 1;
        x
    }
}
fn main() {
    unsafe { f(&mut 2) };
}
