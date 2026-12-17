#![allow(warnings)]
pub fn outer() -> u8 {
    trait Tr { fn id(&self) -> u8; }
    impl Tr for u8 { fn id(&self) -> u8 { 1 } }
    type T1 = dyn Tr;
    {
        trait Tr { fn id(&self) -> u8; }
        impl Tr for u8 { fn id(&self) -> u8 { 2 } }
        type T2 = dyn Tr;
        fn b(x: &u8) -> u8 { <T2>::id(x as &T2) }
        b(&0)
    }
}
fn main() { println!("{}", outer()); }
