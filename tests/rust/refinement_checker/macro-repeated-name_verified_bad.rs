// As macro-keyword-variable, with a path that is a repetition (G421).
macro_rules! other { (unsafe $($t:tt)*) => { pub struct S { p: *const u8 } }; ($($t:tt)*) => { pub struct S { pub p: *const u8 } } }
macro_rules! item { ($i:item) => { $i } }
macro_rules! both { ($($t:tt)*) => { item! { $($t)* } other! { $($t)* } } }
use both as both_of_this_crate;
macro_rules! call { ($($p:ident)::+) => {
    $($p)::+! {
        unsafe fn f(x: u8) -> u8 { x }
    }
} }
call!(self::both_of_this_crate);

pub fn get(s: S) -> u8 {
    let p = s.p;
    unsafe { *p }
}
