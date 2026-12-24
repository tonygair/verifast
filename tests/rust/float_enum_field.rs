// An enum with f32 and f64 fields (attack N1, 2026-12-24: VeriFast crashed with a pattern-match failure in type_is_inhabited, and,
// with a type parameter, in type_is_infinite). A float has values, finitely many: such an enum is inhabited and is not claimed
// to be infinite. Its values stay opaque; float operations are still refused (float_op_*.rs).
#![allow(dead_code)]

pub enum E { A(f64), B(f32), C }

pub enum G<T> { V(T, f64), W }

// A use of each type in a fn's signature is what crashed (the attack's mf1d_f64_enum_decl.rs).
fn pass(e: E) -> E
{ e }

fn pass_g<T>(g: G<T>) -> G<T>
{ g }

fn main() {}
