pub struct P { pub a: u64, pub b: u64, pub c: u64 }

pub fn f() -> P {
    let r = const { P { a: 1, b: 2, c: 3 } };
    r
}

pub fn g() -> [u64; 4] {
    let r = const { [1, 2, 3, 4] };
    r
}

fn main() {}
