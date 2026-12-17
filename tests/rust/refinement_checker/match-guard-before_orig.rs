// The address of `o` is taken before the match: f(Some(1)) is 5.
pub unsafe fn f(o: Option<usize>) -> usize {
    let mut o = o;
    let q = &raw mut o;
    match o {
        Some(ref x) => {
            unsafe { *q = Some(5); }
            *x
        }
        None => 0,
    }
}
fn main() {}
