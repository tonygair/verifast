#![allow(warnings)]
#![feature(const_async_blocks)]
// Only a fn that the async code calls differs, and where everything is.
use std::future::Future;
pub struct D(u8);
impl Drop for D { fn drop(&mut self) { println!("drop {}", self.0); } }
impl D { fn get(&self) -> u8 { self.0 } }
pub fn other() -> u8 {
    let r = 1;
    r
}
pub static mut S: &mut (dyn Future<Output = ()> + Send + Sync) = &mut async {
    let _a = D(other());
    match D(2).get() { _ => {} }
};
pub async fn in_fn() {
    let _a = D(other());
    match D(2).get() { _ => {} }
}
fn main() {}
