pub fn get() -> u8 { 1 }
pub struct S(pub u8);
pub trait Tr { fn f() -> u8; }
impl Tr for u8 { fn f() -> u8 { 1 } }
