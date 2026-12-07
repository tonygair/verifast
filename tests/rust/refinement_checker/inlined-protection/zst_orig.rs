// Reading a value without a size reads no memory. But a reference to such a value has no memory to protect either.
#[derive(Clone, Copy)]
pub struct Z;
pub unsafe fn f(p: *const Z, q: *mut Z) -> Option<Z> {
    let o = Some(unsafe { &*p });
    unsafe { *q = Z; }
    o.map(|x| *x)
}
fn main() {}
