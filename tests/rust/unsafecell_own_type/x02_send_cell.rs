// HONEST (true in Rust): UnsafeCell<u8> is Send. Must verify after stage 3 (is_Send(UnsafeCell<T>) == is_Send(T), with the G284 call
// refusal retired); today it may be refused by that refusal, which is a false refusal, not a should-fail.
#![allow(dead_code)]
use std::cell::UnsafeCell;

unsafe fn needs_send<S>()
//@ req is_Send(typeid(S)) == true;
//@ ens true;
{}

fn ok() { unsafe { needs_send::<UnsafeCell<u8>>(); } }

fn main() {}
