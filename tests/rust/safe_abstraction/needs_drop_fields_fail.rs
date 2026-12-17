// verifast_options{ignore_unwind_paths}

// Counterpart of needs_drop_fields.rs: drop glue inside a field of a field (`Glue` implements `Drop`) still gives the
// outer struct a `_drop` obligation, which is left unproved here and so fails.

pub struct Glue {
    x: u8,
}

impl Drop for Glue {
    fn drop(&mut self) {}
}

pub struct Inner {
    n: usize,
    glue: Glue,
}

pub struct Outer { //~ should_fail
    inner: Inner,
}

//@ pred <Outer>.own(t, s) = true;

fn main() {}
