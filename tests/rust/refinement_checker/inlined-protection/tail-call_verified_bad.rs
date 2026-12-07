pub trait Tr { fn g(&self) -> u32; }
pub unsafe fn f<S: Tr>(o: Option<u32>, p: *const S) -> Option<u32> {
    let r = unsafe { &*p };
    let r = &*r;
    match o { None => None, Some(x) => Some(r.g() ^ x) }
}
fn main() {}
