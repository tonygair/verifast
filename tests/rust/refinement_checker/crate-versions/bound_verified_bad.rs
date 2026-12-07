// The trait is only in the bound of the hidden type. A caller gets the methods of `foo::Tr`.
pub fn f() -> impl foo_old::Tr { 0u8 }
fn main() {}
