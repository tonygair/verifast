// `S::g` is given the closure's only reference. But with `become`, its frame can end, and with it the protection, before other code runs.
pub trait Tr { fn g(&self) -> u32; }
pub unsafe fn f<S: Tr>(o: Option<u32>, p: *const S) -> Option<u32> {
    let r = unsafe { &*p };
    o.map(|x| r.g() ^ x)
}
fn main() {}
