use std::mem::MaybeUninit;
pub fn f() -> &'static MaybeUninit<u8> { const P: &MaybeUninit<u8> = &MaybeUninit::uninit(); P }
fn main() {}
