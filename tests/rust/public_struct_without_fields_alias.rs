// SOUNDNESS (G347): see public_struct_without_fields_own.rs. Other crates can make an S with `Alias {}`.
mod private {
    pub struct S {} //~should_fail

    //@ pred <S>.own(t, s) = false;

    impl S {
        pub fn get(self) -> u8 {
            //@ open <S>.own(_t, self);
            //@ assert false;
            unsafe { *(8 as *const u8) }
        }
    }
}

pub type Alias = private::S;

fn main() {}
