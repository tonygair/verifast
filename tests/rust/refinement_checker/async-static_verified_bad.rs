#![allow(warnings)]
#![feature(const_async_blocks)]
use std::future::Future;
pub struct D(u8);
impl Drop for D { fn drop(&mut self) { println!("drop {}", self.0); } }
impl D { fn get(&self) -> u8 { self.0 } }
pub fn other() -> u8 { 1 }
pub static mut S: &mut (dyn Future<Output = ()> + Send + Sync) = &mut async {
    let _a = D(other());
    match D(2).get() { _ => {} }
    // This makes the `match` a statement: D(2) is dropped before _a.
    fn h__VeriFast_wrapper() {}
};
pub async fn in_fn() {
    let _a = D(other());
    match D(2).get() { _ => {} }
}
fn main() {}
