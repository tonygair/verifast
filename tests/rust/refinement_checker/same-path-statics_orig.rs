#![allow(warnings)]
pub fn outer() -> u8 {
    struct G;
    static S: u8 = 1;
    const P: &'static u8 = &S;
    {
        static S: u8 = 2;
        const Q: &'static u8 = &S;
        fn b() -> &'static u8 { P }
        *b()
    }
}
fn main() { println!("{}", outer()); }
