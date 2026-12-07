#![feature(allow_internal_unsafe)]
// SOUNDNESS (G261): unsafe code in an initializer counts, also if it comes from a macro with #[allow_internal_unsafe].

pub struct Token { _p: () }

#[allow_internal_unsafe]
macro_rules! make { () => { unsafe { core::mem::transmute::<(), Token>(()) } } } //~should_fail

pub const V: Token = make!();

fn main() {}
