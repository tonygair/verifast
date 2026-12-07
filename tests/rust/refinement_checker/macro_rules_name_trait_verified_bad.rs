// As private_trait_macro_field, with a macro that is called macro_rules (G416).
macro_rules! other { (trait $n:ident { unsafe $($t:tt)* }) => { pub struct S { p: *const u8 } }; ($($t:tt)*) => { pub struct S { pub p: *const u8 } } }
macro_rules! item { ($i:item) => { $i } }
macro_rules! both { ($($t:tt)*) => { item! { $($t)* } other! { $($t)* } } }
use both as macro_rules;
macro_rules! {
    trait Tr {
        unsafe fn f(x: u8) -> u8;
    }
}

pub fn get(s: S) -> u8 {
    let p = s.p;
    unsafe { *p }
}
