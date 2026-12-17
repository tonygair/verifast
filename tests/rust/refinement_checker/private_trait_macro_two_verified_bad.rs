// One text makes a private and a public trait. Another crate can implement the public one (G408).
macro_rules! mk { ($v:vis $n:ident) => {
    $v trait $n {
        unsafe fn f(x: u8) -> u8;
    }
} }
mk!(pub(crate) A);
mk!(pub B);
pub fn generic<T: B>() -> u8 {
    let r = unsafe { T::f(3) };
    if r == 3 { r } else { unsafe { *(8 as *const u8) } }
}
