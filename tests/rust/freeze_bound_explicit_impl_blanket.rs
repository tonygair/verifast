// As freeze_bound_explicit_impl.rs; the impl is for every instance of a generic type.

#![feature(freeze)]
#![feature(freeze_impls)]
#![allow(dead_code)]

use std::cell::UnsafeCell;
use std::marker::Freeze;

pub struct W<T> { v: UnsafeCell<T> }

unsafe impl<T> Freeze for W<T> {} //~should_fail

fn main() {}
