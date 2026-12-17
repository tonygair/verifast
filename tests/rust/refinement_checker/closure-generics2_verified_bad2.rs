pub fn cap<T: Copy>(o: Option<usize>, a: T, b: T) -> Option<(T, usize)> { o.map(|x| (a, x)) }
pub fn sz<T, U>(o: Option<usize>) -> Option<usize> { o.map(|x| std::mem::size_of::<U>()) }
pub fn cn<const M: usize, const N: usize>(o: Option<usize>) -> Option<usize> { o.map(|x| N) }
fn main() {}
