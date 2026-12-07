pub fn f(b: bool) -> &'static [u8] {
    //@ assert true;
    if b { b"0," } else { b"inf" }
}

fn main() {}
