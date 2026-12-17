// The closure captures `&mut self.a`, which is protected until the closure returns. `self` itself is not protected, because S is not Unpin. So `main`
// has undefined behavior here, but not in the verified version.
use std::marker::PhantomPinned;
pub struct S { a: u32, _p: PhantomPinned }
impl S {
    pub unsafe fn set(&mut self, o: Option<u32>, q: *mut u32) -> Option<()> {
        o.map(|x| unsafe { self.a = x; *q = 2; })
    }
}
fn main() {
    let mut s = S { a: 0, _p: PhantomPinned };
    let p = &raw mut s;
    unsafe { let q = &raw mut (*p).a; (*p).set(Some(1), q); }
}
