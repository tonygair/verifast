// These macros are fine (see macro_exposes_field.rs): other crates cannot use `new_s`, and for what they pass to `five`, the names in it are
// looked up where they use it.
#![feature(decl_macro)]

pub struct S { v: u8 }

//@ pred <S>.own(t, s) = s.v == 1;

macro new_s($v:expr) { S { v: $v } }

#[macro_export]
macro_rules! five { () => { 5 } }

impl S {
    pub fn new() -> S {
        let r = new_s!(1);
        //@ close <S>.own(_t, r);
        r
    }
}

fn main() {}
