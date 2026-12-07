// SOUNDNESS (G354): no predicate is written, so the own of Token is false, and `get` verifies. But other crates can call `Token::V.get()`.

pub struct Token { _p: () }

impl Token {
    pub const V: Token = Token { _p: () }; //~should_fail

    pub fn get(self) -> u8 {
        //@ open Token_own(_t, self);
        //@ assert false;
        unsafe { *(8 as *const u8) }
    }
}

fn main() {}
