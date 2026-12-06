// f(Some(1)) is 1.
pub unsafe fn f(o: Option<usize>) -> usize {
    let mut o = o;
    let q = match o { Some(ref mut y) => y as *mut usize, None => return 0 };
    match o {
        Some(x) => {
            unsafe { *q = 5; }
            x
        }
        None => 0,
    }
}
fn main() {}
