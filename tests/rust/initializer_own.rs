// SOUNDNESS (G241): the initializer has no unsafe code, but it makes an S that does not satisfy <S>.own, which `set` relies on.

pub struct S { p: *mut u8 }

/*@
pred <S>.own(t, s) = *s.p |-> ?_;
@*/

impl S {
    pub const BAD: S = S { p: 8 as *mut u8 }; //~should_fail

    pub fn set(self)
    {
        //@ open S_own(_t, self);
        unsafe { *self.p = 1; }
        //@ leak *self.p |-> _;
    }
}

fn main() {}
