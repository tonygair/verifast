// The closure calls a fn that returns the line it is called from.
#![allow(dead_code, non_snake_case)]

#[track_caller]
fn line() -> u32 { std::panic::Location::caller().line() }

fn put(_x: u32) {}

fn g<F: FnOnce(u32) -> R, R>(f: F, a: u32) -> R { put(1); f(a) }

pub fn h(a: u32) -> u32 { g(|x| { put(x); line() }, a) }

fn main() {}
