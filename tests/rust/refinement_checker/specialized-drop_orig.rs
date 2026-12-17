pub struct D;
impl Drop for D { fn drop(&mut self) { println!("drop"); } }

fn g<T>(_t: T) {}

pub fn f(d: D) { g(d) }

fn main() { f(D); }
