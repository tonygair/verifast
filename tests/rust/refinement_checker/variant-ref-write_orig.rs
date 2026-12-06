pub unsafe fn f(o: Option<usize>) -> usize {
    let mut o = o;
    match o {
        Some(ref x) => {
            let p = &raw const o;
            let q = p as *mut Option<usize>;
            unsafe { *q = Some(5); }
            *x
        }
        None => 0,
    }
}
fn main() { println!("{}", unsafe { f(Some(1)) }); }
