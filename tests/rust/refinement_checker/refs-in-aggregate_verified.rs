pub enum E<'a> { L(&'a usize, &'a usize), R(&'a usize, &'a usize) }
fn g(e: E) -> bool { match e { E::L(a, b) => *a < *b, E::R(a, b) => *a > *b } }
fn h(t: (&usize, &usize)) -> bool { std::ptr::eq(t.0, t.1) }
pub fn f(a: usize, b: usize) -> bool { let x = a; let y = b; let r = g(E::L(&x, &y)); r }
pub fn k(a: usize) -> bool { let x = a; let y = a; let r = h((&x, &y)); r }
fn main() {}
