// `unsafe impl Freeze for E {}` is a claim that VeriFast does not check, and here it is false: E has an UnsafeCell. With it,
// rustc lets E instantiate a type parameter bounded by Freeze, and safe fns rely on such bounds (freeze_bound.rs), also
// those of other crates. So a crate with an explicit impl of Freeze is refused.

#![feature(freeze)]
#![feature(freeze_impls)]
#![allow(dead_code)]

use std::cell::UnsafeCell;
use std::marker::Freeze;

pub enum E { A(UnsafeCell<u8>), B }

unsafe impl Freeze for E {} //~should_fail

fn main() {}
