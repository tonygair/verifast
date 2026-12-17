// BAD: the named fn is at another line than the closure, so h returns another number.
#![allow(dead_code, non_snake_case)]

#[track_caller]
fn line() -> u32 { std::panic::Location::caller().line() }

fn put(_x: u32) {}

fn g<F: FnOnce(u32) -> R, R>(f: F, a: u32) -> R { put(1); f(a) }

pub fn h(a: u32) -> u32 { g__VeriFast_specialized(a) }

fn g__VeriFast_specialized(a: u32) -> u32 { put(1); h__VeriFast_closure(a) }

fn h__VeriFast_closure(x: u32) -> u32 { put(x); line() }

fn main() {}
