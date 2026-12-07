pub struct S { n: i32 }
impl Drop for S { fn drop(&mut self) {} }

fn get(s: &S) -> i32 { s.n }

pub fn f(mut s: S) -> i32 { s.n = 2; get(&s) }

fn main() { std::process::exit(f(S { n: 1 })); }
