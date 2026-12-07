// VeriFast does not support dyn types in verified code, so it already stops at the type, before the coercion (see unsizing_coercions.rs).
#![allow(dead_code)]
use std::fmt::Debug;

pub fn to_dyn(a: *const u8) {
    let _d = a as *const dyn Debug; //~should_fail
}

fn main() {}
