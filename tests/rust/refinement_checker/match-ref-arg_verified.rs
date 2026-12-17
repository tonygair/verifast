// The reference itself is passed on, so it is not replaced by a copy of the field.
fn g(x: &usize) -> usize { *x }
pub fn f(o: Option<usize>) -> usize {
    match o { Some(ref x) => { let r = g(x); r } None => 0 }
}
fn main() {}
