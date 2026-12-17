// SOUNDNESS (G414): G::B has index 1 and is stored as 2, and G::A(true) is stored as 1.
#![allow(incomplete_features)]
#![feature(adt_const_params)]
use std::marker::ConstParamTy;

#[derive(ConstParamTy, PartialEq, Eq)]
pub enum G { A(bool), B, C }
pub const K: G = G::A(true);

fn same__VeriFast_wrapper<const X: G>() -> G {
    X
}

pub fn get() -> G {
    same__VeriFast_wrapper::<{ G::B }>()
}

fn main() {}
