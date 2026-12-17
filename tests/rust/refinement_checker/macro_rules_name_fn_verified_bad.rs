// As macro_rules_name_trait, with a private fn (G416).
macro_rules! other { (unsafe $($t:tt)*) => { pub struct S { p: *const u8 } }; ($($t:tt)*) => { pub struct S { pub p: *const u8 } } }
macro_rules! item { ($i:item) => { $i } }
macro_rules! both { ($($t:tt)*) => { item! { $($t)* } other! { $($t)* } } }
use both as macro_rules;
macro_rules! {
    unsafe fn f(x: u8) -> u8 { x }
}

pub fn get(s: S) -> u8 {
    let p = s.p;
    unsafe { *p }
}
