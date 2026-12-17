fn sz<T>(o: Option<usize>) -> Option<usize> { o.map(|x| std::mem::size_of::<T>()) }
pub fn f(o: Option<usize>) -> Option<usize> { sz::<u8>(o) }
fn main() {}
