#![allow(warnings)]
#![feature(const_async_blocks)]
// The MIR of an async block is not exported. The `match` is its tail expression, so (before edition 2024) D(2) is dropped after _a.
use std::future::Future;
pub struct D(u8);
impl Drop for D { fn drop(&mut self) { println!("drop {}", self.0); } }
impl D { fn get(&self) -> u8 { self.0 } }
pub fn other() -> u8 { 1 }
pub static mut S: &mut (dyn Future<Output = ()> + Send + Sync) = &mut async {
    let _a = D(other());
    match D(2).get() { _ => {} }
};
pub async fn in_fn() {
    let _a = D(other());
    match D(2).get() { _ => {} }
}
fn main() {}
