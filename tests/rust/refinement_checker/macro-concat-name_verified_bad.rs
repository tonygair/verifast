// As macro-keyword-variable, with a name that is put together (G421).
#![feature(macro_metavar_expr_concat)]
macro_rules! other { (unsafe $($t:tt)*) => { pub struct S { p: *const u8 } }; ($($t:tt)*) => { pub struct S { pub p: *const u8 } } }
macro_rules! item { ($i:item) => { $i } }
macro_rules! both { ($($t:tt)*) => { item! { $($t)* } other! { $($t)* } } }
macro_rules! call { ($a:ident) => {
    ${concat($a, th)}! {
        unsafe fn f(x: u8) -> u8 { x }
    }
} }
call!(bo);

pub fn get(s: S) -> u8 {
    let p = s.p;
    unsafe { *p }
}
