// SOUNDNESS (G347): other crates can make an S, so <S>.own cannot be more than true. It was false.
pub struct S;

impl S {
    pub fn get(self) -> u8 {
        //@ open S_own(_t, self);
        //@ assert false; //~should_fail
        unsafe { *(8 as *const u8) }
    }
}

fn main() {}
