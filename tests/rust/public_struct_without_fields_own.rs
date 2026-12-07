// SOUNDNESS (G347): other crates can make an S, and they do not prove <S>.own.
pub struct S; //~should_fail

//@ pred <S>.own(t, s) = false;

impl S {
    pub fn get(self) -> u8 {
        //@ open <S>.own(_t, self);
        //@ assert false;
        unsafe { *(8 as *const u8) }
    }
}

fn main() {}
