pub trait P { type A; } pub trait Q { type A; }
impl P for u8 { type A = u16; }
pub fn f<T: P + Q>() -> usize { std::mem::size_of::<<T as P>::A>() }
fn main() {}
