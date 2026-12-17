// A constant that rustc keeps in memory: some value of its type (G175)
pub struct P { pub a: u64, pub b: u64, pub c: u64 }

const C: P = P { a: 1, b: 2, c: 3 };

unsafe fn get() -> P
//@ req true;
//@ ens true;
{
    C
}

unsafe fn get_value() -> P
//@ req true;
//@ ens result.a == 2; //~should_fail
{
    C
}

fn main() {}
