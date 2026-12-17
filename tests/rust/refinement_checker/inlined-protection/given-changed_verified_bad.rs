// The first call is given `x`, but it can also change `x`. So the second call need not be given the reference that the closure was given.
pub trait Tr { fn g(x: &u32, p: *mut &u32); fn h(x: &u32); }
pub fn f<S: Tr>(o: Option<&u32>) -> Option<u32> {
    match o { None => None, Some(mut x) => Some({ let y = *x; S::g(x, &raw mut x); S::h(x); y }) }
}
fn main() {}
