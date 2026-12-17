// SOUNDNESS (G348): as macro_exposes_unsafe.rs, but the unsafe code can be in a file that the macro includes.

#[macro_export]
macro_rules! m { () => { include!("part.rs") } } //~should_fail

fn main() {}
