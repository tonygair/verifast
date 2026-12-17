// SOUNDNESS (G354): the own of Outer says nothing about the Token in it, and the initializer takes that Token out.

pub struct Token { _p: () }

pub struct Outer { t: Token }

/*@
pred <Outer>.own(t, s) = true;
@*/

impl Outer {
    pub const fn new() -> Outer {
        let r = Outer { t: Token { _p: () } };
        //@ close Outer_own(_t, r);
        r
    }
}

pub const V: Token = Outer::new().t; //~should_fail

impl Token {
    pub fn get(self) -> u8 {
        //@ open Token_own(_t, self);
        //@ assert false;
        unsafe { *(8 as *const u8) }
    }
}

fn main() {}
