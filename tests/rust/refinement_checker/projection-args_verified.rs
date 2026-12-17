pub trait Tr<X> { type A; type G<Y>; }
pub fn targ<T: Tr<u8> + Tr<u16>>() -> usize { let n = std::mem::size_of::<<T as Tr<u8>>::A>(); n }
pub fn garg<T: Tr<u8>>() -> usize { let n = std::mem::size_of::<<T as Tr<u8>>::G<u32>>(); n }
pub fn selfty<V: Tr<u8>, W: Tr<u8>>() -> usize { let n = std::mem::size_of::<<V as Tr<u8>>::A>(); n }
fn main() {}
