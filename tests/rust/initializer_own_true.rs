// An initializer may make a value of a struct if every value satisfies the struct's own. And if only a number comes out, it may do more.

pub struct Flags(u8);

//@ pred <Flags>.own(t, s) = true;

impl Flags {
    pub const A: Flags = Flags(1);
    pub const B: Flags = unsafe { core::mem::transmute::<u8, Flags>(2) };

    pub fn bits(self) -> u8 {
        //@ open Flags_own(_t, self);
        self.0
    }
}

pub struct Name { s: &'static str }
pub const LENGTH: usize = Name { s: "abc" }.s.len();

fn main() {}
