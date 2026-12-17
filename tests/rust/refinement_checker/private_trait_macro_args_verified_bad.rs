// `other` sees the tokens of the trait's fn, and makes a struct of another size if there is an `unsafe` (G407).
macro_rules! other { (unsafe $($t:tt)*) => { pub struct S(pub u16); }; ($($t:tt)*) => { pub struct S(pub u8); } }
macro_rules! both { ($($t:tt)*) => { trait Tr { $($t)* } other! { $($t)* } } }
both! {
    unsafe fn f(x: u8) -> u8;
}
pub fn size() -> usize { std::mem::size_of::<S>() }
