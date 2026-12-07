pub fn get() -> u8 { 2 }
pub struct S(pub u64);
pub trait Tr { fn f() -> u8; }
impl Tr for u8 { fn f() -> u8 { 2 } }
