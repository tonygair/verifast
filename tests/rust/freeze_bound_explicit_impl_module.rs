// As freeze_bound_explicit_impl.rs; the impl is in a nested module, inside a fn, and names Freeze through an alias.

#![feature(freeze)]
#![feature(freeze_impls)]
#![allow(dead_code)]

pub mod outer {
    pub mod inner {
        pub struct M { v: std::cell::UnsafeCell<u8> }

        fn f() {
            use std::marker::Freeze as Harmless;
            unsafe impl Harmless for M {} //~should_fail
        }
    }
}

fn main() {}
