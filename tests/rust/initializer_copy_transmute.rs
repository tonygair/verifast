// SOUNDNESS (G354): no predicate is written, so the own of P is false, and `get` verifies. But other crates can call `P::C.get()`.
// The initializer makes a P without naming its fields.

pub struct P { x: i32 }

impl Copy for P {}

impl Clone for P {
    fn clone(&self) -> P {
        loop {
            //@ inv thread_token(_t);
        }
    }
}

/*@
lem steal(t: thread_id_t, p: P)
    req P_own(t, p);
    ens *(8 as *u8) |-> 0;
{
    open P_own(t, p);
}
@*/

impl P {
    pub const C: P = unsafe { std::mem::transmute(0i32) }; //~should_fail

    pub fn get(self) {
        //@ steal(_t, self);
        unsafe { *(8 as *mut u8) = 1; }
        //@ leak *(8 as *u8) |-> _;
    }
}

fn main() {}
