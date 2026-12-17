// The field is public only without `unsafe`. Then safe code of another crate can call `get` with any pointer (G407).
macro_rules! other { (unsafe $($t:tt)*) => { pub struct S { p: *const u8 } }; ($($t:tt)*) => { pub struct S { pub p: *const u8 } } }
macro_rules! both { ($($t:tt)*) => { trait Tr { $($t)* } other! { $($t)* } } }
both! {
    unsafe fn f(x: u8) -> u8;
}

pub fn get(s: S) -> u8 {
    let p = s.p;
    unsafe { *p }
}
