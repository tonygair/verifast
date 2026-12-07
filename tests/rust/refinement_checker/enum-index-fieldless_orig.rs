// An enum without fields is stored as its discriminant, which is also the index here.
#![allow(incomplete_features)]
#![feature(adt_const_params)]
use std::marker::ConstParamTy;

#[derive(ConstParamTy, PartialEq, Eq)]
pub enum G { A, B, C }
pub const K: G = G::B;

pub fn get() -> G {
    K
}

fn main() {}
