// As std_lookalike.rs; this crate is given the name core. (`extern crate alloc as std`, the compiler's alloc, is accepted: see
// safe_abstraction/linked_list.)

#![allow(dead_code)]

extern crate self as core; //~should_fail

pub mod cell {
    pub struct UnsafeCell<T> { pub v: T }
}

fn main() {}
