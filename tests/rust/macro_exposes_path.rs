// SOUNDNESS (G348): as macro_exposes_include.rs, but the file is that of a module. The attribute can be inside another one.

#[macro_export]
macro_rules! m { () => { #[cfg_attr(all(), path = "/part.rs")] mod part; } } //~should_fail

fn main() {}
