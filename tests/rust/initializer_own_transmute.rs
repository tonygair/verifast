// As initializer_own.rs, with a transmute from a number.

pub struct S { a: usize }

/*@
pred <S>.own(t, s) = *(s.a as *u8) |-> ?_;
@*/

pub static BAD: S = unsafe { std::mem::transmute(8usize) }; //~should_fail

fn main() {}
