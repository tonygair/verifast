pub fn f(b: bool) -> &'static [u8] {
    if b { b"0." } else { b"inf" }
}

fn main() {}
