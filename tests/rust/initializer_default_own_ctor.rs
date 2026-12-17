// As initializer_default_own.rs, but the constant hands out the private constructor.

pub struct Token(u8);

impl Token {
    pub const MAKE: fn(u8) -> Token = Token; //~should_fail

    pub fn get(self) -> u8 {
        //@ open Token_own(_t, self);
        //@ assert false;
        unsafe { *(8 as *const u8) }
    }
}

fn main() {}
