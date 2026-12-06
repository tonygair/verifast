// SOUNDNESS (G252). Everyone can make a U. But its ownership was False, as for a struct with private fields only.
#![crate_type = "lib"]

pub struct U;

/*@
lem get(t: thread_id_t, u: U)
    req U_own(t, u);
    ens *(8 as *u8) |-> _; //~should_fail
{
    open U_own(t, u);
}
@*/

impl U {
    pub fn boom(self) {
        //@ get(_t, self);
        unsafe { *(8 as *mut u8) = 1; }
        //@ leak *(8 as *u8) |-> _;
    }
}

// Safe fns can now return a U.
pub fn new() -> U {
    let u = U;
    //@ close U_own(_t, u);
    u
}
