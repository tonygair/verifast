pub fn f() -> &'static &'static u32 { &&2 }
fn main() { println!("{}", f()); }
