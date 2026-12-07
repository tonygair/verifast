// SOUNDNESS (G354): that the own of O is true says nothing about the Token in it. So an initializer must not take it out.

pub struct Token { _p: () }
pub struct O { t: Token }

//@ pred <O>.own(t, s) = true;

impl O {
    pub const fn new() -> O {
        let r = O { t: Token { _p: () } };
        //@ close O_own(_t, r);
        r
    }
}

pub const V: Token = O::new().t; //~should_fail

fn main() {}
