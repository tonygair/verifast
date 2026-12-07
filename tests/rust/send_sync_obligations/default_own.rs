// SOUNDNESS (G283): see default_ok.rs.
pub struct W<T> { pub v: T } //~should_fail
unsafe impl<T> Send for W<T> {}
fn main() {}
