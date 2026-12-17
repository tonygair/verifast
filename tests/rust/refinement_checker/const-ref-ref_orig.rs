pub fn f() -> &'static &'static u32 { &&1 }
fn main() { println!("{}", f()); }
