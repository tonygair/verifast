use std::marker::PhantomPinned;
pub struct S { a: u32, _p: PhantomPinned }
impl S {
    pub unsafe fn set(&mut self, o: Option<u32>, q: *mut u32) -> Option<()> {
        let a = &mut self.a;
        match o { None => None, Some(x) => Some(unsafe { *a = x; *q = 2; }) }
    }
}
fn main() {
    let mut s = S { a: 0, _p: PhantomPinned };
    let p = &raw mut s;
    unsafe { let q = &raw mut (*p).a; (*p).set(Some(1), q); }
}
