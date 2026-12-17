fn sz<T>(o: Option<usize>) -> Option<usize> { o.map(|x| { let n = std::mem::size_of::<T>(); n }) }
pub fn f(o: Option<usize>) -> Option<usize> { let r = sz::<u8>(o); r }
fn main() {}
