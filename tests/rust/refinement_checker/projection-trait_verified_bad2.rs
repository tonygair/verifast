pub trait P { type A; } pub trait Q { type A; }
impl P for u8 { type A = u32; }
pub fn f<T: P + Q>() -> usize { let n = std::mem::size_of::<<T as P>::A>(); n }
fn main() {}
