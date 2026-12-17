// Nothing can mention these consts, so it does not matter that they have the same path. The bodies of `f` differ.
pub trait Tr { fn g(x: u8) -> u8; }
const _: () = {
    static X: u8 = 1;
    impl Tr for u8 { fn g(x: u8) -> u8 { x ^ X } }
};
const _: () = {
    static Y: u8 = 2;
    impl Tr for u16 { fn g(x: u8) -> u8 { x ^ Y } }
};
pub fn f(x: u8) -> u8 { <u8 as Tr>::g(x) }
