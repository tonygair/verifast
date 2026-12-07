use std::marker::PhantomPinned;
pub struct S<N>(*mut [usize; 2], usize, N);
pub unsafe fn f<N: Unpin>(s: &mut S<N>) {
    unsafe {
        let a: &mut [usize] = &mut *s.0;
        a.swap(s.1, 0)
    }
}
pub struct Mine(PhantomPinned);
impl Unpin for Mine {}
fn main() {
    let mut a = [0usize; 2];
    let p = &raw mut a;
    let s = p as *mut S<Mine>;
    unsafe {
        s.write(S(p, 1, Mine(PhantomPinned)));
        f(&mut *s);
    }
}
