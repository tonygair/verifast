#![allow(warnings)]
pub fn outer() -> usize {
    type A = S;
    struct S(u8);
    {
        type B = S;
        struct S(u64);
        fn b() -> usize { std::mem::size_of::<A>() }
        b()
    }
}
fn main() { println!("{}", outer()); }
