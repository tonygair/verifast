// What G347's repair leaves alone, and what it makes possible (see public_struct_without_fields.rs)
pub struct Unit;

impl Unit {
    pub fn new() -> Unit {
        let r = Unit;
        //@ close Unit_own(_t, r);
        r
    }
}

// Other crates cannot make a Token: its field is private.
pub struct Token { _p: () }

//@ pred <Token>.own(t, s) = false;

impl Token {
    pub fn get(self) -> u8 {
        //@ open <Token>.own(_t, self);
        //@ assert false;
        unsafe { *(8 as *const u8) }
    }
}

// Other crates cannot name a Local.
struct Local;

//@ pred <Local>.own(t, s) = true;

fn main() {}
