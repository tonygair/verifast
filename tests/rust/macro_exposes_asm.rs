// SOUNDNESS (G348): see macro_exposes_unsafe.rs. `forbid(unsafe_code)` does not see assembly from another crate's macro either.
pub use std::arch::global_asm as harmless; //~should_fail

#[macro_export]
macro_rules! m { () => { $crate::harmless!(""); } }

fn main() {}
