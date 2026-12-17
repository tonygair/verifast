// SOUNDNESS (G283). Here, the path of Send is k::marker::Send, so VeriFast did not see the impl.
#![feature(no_core)]
#![no_core]
#![allow(internal_features)]

extern crate core as k; //~should_fail

use k::prelude::rust_2021::*;

pub struct W<T> { pub v: T }
unsafe impl<T> Send for W<T> {}
