pub struct D;
impl Drop for D { fn drop(&mut self) { println!("drop"); } }

fn g<T>(_t: T) {}
fn g__VeriFast_specialized(t: D) { std::mem::forget(t) }

pub fn f(d: D) { g__VeriFast_specialized(d) }

fn main() { f(D); }
