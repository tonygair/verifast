// An overflow in a build with overflow checks unwinds. The MIR that is verified has no such edge.

// 1. The contract says that inc never unwinds.
unsafe fn inc(n: u8) -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    n + 1
}

pub struct Guard { p: *mut u8 }

/*@
pred <Guard>.own(t, g) = *g.p |-> ?v;
@*/

impl Drop for Guard {
    fn drop<'a>(&'a mut self)
    {
        //@ open Guard_full_borrow_content(_t, self)();
        //@ open Guard_own(_t, _);
        let p = self.p;
        unsafe { *p = 42; }
        //@ leak *p |-> _;
    }
}

// 2. The guard is broken for a moment. Nothing can unwind in between, says the proof.
unsafe fn run(x: *mut u8, n: u8) -> u8
//@ req thread_token(?t) &*& *x |-> ?v;
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut g = Guard { p: x };
    g.p = 8 as *mut u8;
    let r = (-(n as i8)) as u8;
    g.p = x;
    //@ close Guard_own(t, g);
    r
}

fn main() {
    let n = std::env::args().count() as u8; // 1
    let b = Box::into_raw(Box::new(0u8));
    unsafe { run(b, n.wrapping_add(127)); } // 128
    println!("returned");
}
