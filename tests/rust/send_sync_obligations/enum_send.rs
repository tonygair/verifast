// SOUNDNESS (G283). VeriFast has no proof obligations for an enum.
pub enum E<T> { A(T), B }
unsafe impl<T> Send for E<T> {} //~should_fail
fn main() {}
