// SOUNDNESS (G337): `get` relies on <S>.own, but with the macro, safe code in another crate can make an S that does not satisfy it: `m!(2)`.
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

pub macro m($v:expr) { S { v: $v } } //~should_fail

fn main() {}
