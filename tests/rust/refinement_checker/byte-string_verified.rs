pub fn f(b: bool) -> &'static [u8] {
    //@ assert true;
    let r: &'static [u8] = if b { b"0." } else { b"inf" };
    r
}

fn main() {}
