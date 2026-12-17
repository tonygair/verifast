// Dropping a closure drops what it captures (G232). VeriFast took a closure that captures something for `()`, and so skipped the drop of
// the captured value: boom verified, and crashed.

#![allow(dead_code)]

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

unsafe fn boom()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let g = Guard { p: 8 as *mut u8 };
    //@ close_tuple_0_own(t);
    //@ close_closure_own::<{closure 0}>(t);
    {
        let _c = move || { let _x = &g; };
    } //~should_fail
    std::process::abort();
}

// The same for a closure inside a tuple
unsafe fn boom_nested()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let g = Guard { p: 8 as *mut u8 };
    {
        let _c = (move || { let _x = &g; }, 1u8);
    } //~should_fail
    std::process::abort();
}

// Overwriting a variable drops its old value.
unsafe fn boom_assign()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let g = Guard { p: 8 as *mut u8 };
    let mut c = Some(move || { let _x = &g; });
    c = None; //~should_fail
    std::process::abort();
}

// A closure whose captures need no drop is not dropped.
unsafe fn no_drop(x: usize)
//@ req true;
//@ ens true;
{
    let _c = move || x;
}

fn main() {}
