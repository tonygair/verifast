// These macros are fine (see macro_exposes_unsafe.rs): other crates cannot use `one`, and the output of `two` is safe code.
macro_rules! one { ($p:expr) => { unsafe { *$p } } }

/// Not unsafe
#[macro_export]
macro_rules! two { () => { 2 } }

/// Words that are refused only in other places
#[macro_export]
macro_rules! words { ($x:expr) => { { let linkage = concat!("a", "b"); [$x, linkage].concat() } } }

pub fn get() -> u8 {
    let x: u8 = 1;
    let p = &raw const x;
    one!(p)
}

fn main() {}
