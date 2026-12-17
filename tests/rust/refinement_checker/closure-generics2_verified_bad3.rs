pub fn cap<T: Copy>(o: Option<usize>, a: T, b: T) -> Option<(T, usize)> { o.map(|x| (a, x)) }
pub fn sz<T, U>(o: Option<usize>) -> Option<usize> { o.map(|x| std::mem::size_of::<T>()) }
pub fn cn<const N: usize, const M: usize>(o: Option<usize>) -> Option<usize> { o.map(|x| N) }
fn main() {}
