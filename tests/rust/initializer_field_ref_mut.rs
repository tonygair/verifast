// SOUNDNESS (G354): a verified fn makes the value, but then the initializer changes a private field through a `ref mut` binding.

pub struct Zero { x: u8 }

/*@
pred <Zero>.own(t, s) = s.x == 0;
@*/

impl Zero {
    pub const fn new() -> Zero {
        let r = Zero { x: 0 };
        //@ close Zero_own(_t, r);
        r
    }

    pub const V: Zero = { let mut e = Zero::new(); let ref mut r = e.x; *r = 1; e }; //~should_fail

    pub fn get(self) -> u8 {
        //@ open Zero_own(_t, self);
        if self.x != 0 {
            //@ assert false;
            unsafe { *(8 as *const u8) }
        } else {
            0
        }
    }
}

fn main() {}
