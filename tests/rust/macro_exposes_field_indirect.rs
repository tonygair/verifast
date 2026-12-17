// SOUNDNESS (G337): as macro_exposes_field.rs. Other crates cannot use `make`, but they can use `m`, whose names are looked up where `make` is.
#![feature(decl_macro)]

pub struct S { v: u8 }

//@ pred <S>.own(t, s) = s.v == 1;

impl S {
    pub fn get(self) -> u8 {
        //@ open <S>.own(_t, self);
        if self.v != 1 {
            //@ assert false;
            unsafe { *(8 as *const u8) }
        } else {
            1
        }
    }
}

macro make($name:ident, $d:tt) {
    #[macro_export]
    macro_rules! $name { ($d v:expr) => { S { v: $d v } } } //~should_fail
}

make!(m, $);

fn main() {}
