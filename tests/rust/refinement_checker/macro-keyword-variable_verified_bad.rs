// The variable of a macro can have a keyword as its name. The text in `$match! { .. }` is the argument of a macro, which can see an added `unsafe` (G421).
macro_rules! other { (unsafe $($t:tt)*) => { pub struct S { p: *const u8 } }; ($($t:tt)*) => { pub struct S { pub p: *const u8 } } }
macro_rules! item { ($i:item) => { $i } }
macro_rules! both { ($($t:tt)*) => { item! { $($t)* } other! { $($t)* } } }
macro_rules! call { ($match:ident) => {
    $match! {
        unsafe fn f(x: u8) -> u8 { x }
    }
} }
call!(both);

pub fn get(s: S) -> u8 {
    let p = s.p;
    unsafe { *p }
}
