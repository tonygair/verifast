// mem::forget asks for nothing and gives nothing. `from_body` proves this contract for the line that core has.

use std::mem;
use std::mem::ManuallyDrop;

struct Guard {
    dst: *mut u8,
}

impl Drop for Guard {
    fn drop<'a>(&'a mut self) {
        std::process::abort();
    }
}

//@ pred <Guard>.own(t, g) = *g.dst |-> _;

// The body of core::mem::forget, with the contract of the trusted spec.
pub fn from_body<T>(value: T)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
//@ safety_proof { leak <T>.own(_t, value); call(); }
{
    let _ = ManuallyDrop::new(value);
}

// A body that drops the value needs the ownership, also if it has the thread token.
pub unsafe fn wrong_body<T>(value: T)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens false;
{
    let _x = value;
} //~should_fail

// The guard's memory is used for something else by the time that the guard is forgotten.
unsafe fn overtaken_guard(p: *mut u8)
//@ req *p |-> _;
//@ ens *p |-> 5;
{
    let guard = Guard { dst: p };
    p.write(5);
    mem::forget(guard);
}

// Without `forget`, the guard's `drop` runs at the end, and that needs its ownership.
unsafe fn without_forget(p: *mut u8)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 5;
{
    let guard = Guard { dst: p };
    p.write(5);
} //~should_fail

// The ownership stays with the caller, who can leak it.
unsafe fn caller_leaks<T>(x: T)
//@ req thread_token(?t) &*& <T>.own(t, x);
//@ ens thread_token(t);
{
    mem::forget(x);
    //@ leak <T>.own(t, x);
}

unsafe fn gives_no_ownership<T>(x: T)
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <T>.own(t, x); //~should_fail
{
    mem::forget(x);
}

unsafe fn proves_nothing<T>(x: T)
//@ req true;
//@ ens true;
{
    mem::forget(x);
    //@ assert false; //~should_fail
}

fn main() {}
