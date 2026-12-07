// The forms of a private trait whose fns may become unsafe. Macros elsewhere in the crate do not matter.
macro_rules! other { (unsafe $($t:tt)*) => { pub struct S(pub u8); }; ($($t:tt)*) => { pub struct S(pub u8); } }
other! { fn f(x: u8) -> u8; }
trait Tr {
    unsafe fn f(x: u8) -> u8;
}
pub fn size() -> usize { std::mem::size_of::<S>() }

mod a {
    pub(crate) trait Tr { unsafe fn f() -> u8; }
    pub mod b {
        pub(super) trait Up { unsafe fn f() -> u8; }
        pub(in crate::a) trait In { unsafe fn f() -> u8; }
        trait Tr { unsafe fn f() -> u8; }
        pub struct X;
        impl Tr for X { unsafe fn f() -> u8 { 2 } }
        pub fn two() -> u8 { unsafe { <X as Tr>::f() } }
    }
    impl Tr for b::X { unsafe fn f() -> u8 { 1 } }
    impl b::Up for b::X { unsafe fn f() -> u8 { 3 } }
    impl b::In for b::X { unsafe fn f() -> u8 { 4 } }
    pub fn one() -> u8 { unsafe { <b::X as Tr>::f() } }
    pub fn up() -> u8 { unsafe { <b::X as b::Up>::f() } }
    pub fn inn() -> u8 { unsafe { <b::X as b::In>::f() } }
}
trait Text {
    /// Doc
    #[must_use] unsafe extern "C" fn c() -> u8;
    unsafe
    /* a comment */ fn d() -> u8;
}
