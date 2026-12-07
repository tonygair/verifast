// The forms of a private trait whose fns may become unsafe. Macros elsewhere in the crate do not matter.
macro_rules! other { (unsafe $($t:tt)*) => { pub struct S(pub u8); }; ($($t:tt)*) => { pub struct S(pub u8); } }
other! { fn f(x: u8) -> u8; }
trait Tr {
    fn f(x: u8) -> u8;
}
pub fn size() -> usize { std::mem::size_of::<S>() }

mod a {
    pub(crate) trait Tr { fn f() -> u8; }
    pub mod b {
        pub(super) trait Up { fn f() -> u8; }
        pub(in crate::a) trait In { fn f() -> u8; }
        trait Tr { fn f() -> u8; }
        pub struct X;
        impl Tr for X { fn f() -> u8 { 2 } }
        pub fn two() -> u8 { <X as Tr>::f() }
    }
    impl Tr for b::X { fn f() -> u8 { 1 } }
    impl b::Up for b::X { fn f() -> u8 { 3 } }
    impl b::In for b::X { fn f() -> u8 { 4 } }
    pub fn one() -> u8 { <b::X as Tr>::f() }
    pub fn up() -> u8 { <b::X as b::Up>::f() }
    pub fn inn() -> u8 { <b::X as b::In>::f() }
}
trait Text {
    /// Doc
    #[must_use] extern "C" fn c() -> u8;
    fn d() -> u8;
}
