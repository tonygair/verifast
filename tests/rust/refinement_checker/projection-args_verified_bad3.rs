pub trait Tr<X> { type A; type G<Y>; }
pub fn targ<T: Tr<u8> + Tr<u16>>() -> usize { std::mem::size_of::<<T as Tr<u8>>::A>() }
pub fn garg<T: Tr<u8>>() -> usize { std::mem::size_of::<<T as Tr<u8>>::G<u32>>() }
pub fn selfty<U: Tr<u8>, T: Tr<u8>>() -> usize { let n = std::mem::size_of::<<T as Tr<u8>>::A>(); n }
fn main() {}
