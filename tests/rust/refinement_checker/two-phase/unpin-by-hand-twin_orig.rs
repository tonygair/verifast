// As unpin-by-hand_orig.rs, without the PhantomPinned. A PhantomData of a type with one does not matter.
use std::marker::{PhantomData, PhantomPinned};
pub struct S(*mut [usize; 2], usize, PhantomData<PhantomPinned>);
impl Unpin for S {}
pub unsafe fn f(s: &mut S) {
    unsafe { <[usize]>::swap(&mut *s.0, s.1, 0) }
}
fn main() {
    let mut a = [0usize; 2];
    let mut s = S(&raw mut a, 1, PhantomData);
    unsafe { f(&mut s) }
}
