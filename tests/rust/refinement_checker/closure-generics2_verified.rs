pub fn cap<T: Copy>(o: Option<usize>, a: T, b: T) -> Option<(T, usize)> { let r = o.map(|x| { let y = x; (a, y) }); r }
pub fn sz<T, U>(o: Option<usize>) -> Option<usize> { o.map(|x| { let n = std::mem::size_of::<T>(); n }) }
pub fn cn<const M: usize, const N: usize>(o: Option<usize>) -> Option<usize> { o.map(|x| { let n = N; n }) }
fn main() {}
