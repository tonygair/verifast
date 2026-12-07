// SOUNDNESS (G341): the two statics have the same path.
pub trait Tr { const P: &'static u8; }
const _: () = {
    static X: u8 = 1;
    impl Tr for u8 { const P: &'static u8 = &X; }
};
const _: () = {
    static X: u8 = 2;
    impl Tr for u16 { const P: &'static u8 = &X; }
};
pub fn f() -> &'static u8 { <u8 as Tr>::P }
