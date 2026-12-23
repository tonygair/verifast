// verifast_options{ignore_unwind_paths}
// Must fail: `Clone::clone` is a std trait fn, but the call runs this crate's impl, whose body is verified against its own contract only.

struct S { x: u8 }

impl Clone for S {
    fn clone(&self) -> S {
        S { x: 0 }
    }
}

fn caller(s: &S) -> S {
    s.clone() //~contract_clone__alt
}

fn main() {}
