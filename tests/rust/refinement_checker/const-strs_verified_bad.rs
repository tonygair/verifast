pub fn f() -> &'static [&'static str; 2] { &["ab", "ce"] }
fn main() { println!("{:?}", f()); }
