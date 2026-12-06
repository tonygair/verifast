// SOUNDNESS (G252). P has private fields only, and no explicit type predicates. So its ownership is False: nothing that is verified can give safe
// code a P. But the initializer of a constant, which is not verified, could make one, and `boom` is then called with a P.
#![crate_type = "lib"]

pub struct P { x: i32 }

/*@
lem get(t: thread_id_t, p: P)
    req P_own(t, p);
    ens *(8 as *u8) |-> _;
{
    open P_own(t, p);
}
@*/

pub const ORIGIN: P = P { x: 0 }; //~should_fail

impl P {
    pub fn boom(self) {
        //@ get(_t, self);
        unsafe { *(8 as *mut u8) = 1; }
        //@ leak *(8 as *u8) |-> _;
    }
}
