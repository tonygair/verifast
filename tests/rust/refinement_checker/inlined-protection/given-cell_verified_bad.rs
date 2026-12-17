// `S::g` is given `s`, but not `x`. It can write to what `x` points to, for example through a Cell in `s`.
pub trait Tr { fn g(&self); }
pub unsafe fn f<S: Tr>(p: *const u32, s: &S) -> Option<u32> {
    let o = Some(unsafe { &*p });
    let s = &*s;
    match o { None => None, Some(x) => Some({ let y = *x; s.g(); y }) }
}
fn main() {}
