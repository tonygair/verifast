pub fn f() -> &'static [&'static str; 2] { &["ab", "cd"] }
fn main() { println!("{:?}", f()); }
