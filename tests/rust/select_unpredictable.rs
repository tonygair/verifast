// The spec of std::hint::select_unpredictable: it returns the chosen value and drops the other one, which can panic.

#![allow(dead_code)]

// The contract of the spec, for any T.
unsafe fn select<T>(c: bool, x: T, y: T) -> T
//@ req thread_token(?t) &*& <T>.own(t, x) &*& <T>.own(t, y);
//@ ens thread_token(t) &*& <T>.own(t, result) &*& result == if c { x } else { y };
//@ on_unwind_ens thread_token(t);
{
    std::hint::select_unpredictable(c, x, y)
}

// A fn with a body that does the same has this contract too.
unsafe fn select_by_hand<T>(c: bool, x: T, y: T) -> T
//@ req thread_token(?t) &*& <T>.own(t, x) &*& <T>.own(t, y);
//@ ens thread_token(t) &*& <T>.own(t, result) &*& result == if c { x } else { y };
//@ on_unwind_ens thread_token(t);
{
    if c {
        std::mem::drop(y);
        x
    } else {
        std::mem::drop(x);
        y
    }
}

unsafe fn wrong_value(c: bool, x: u8, y: u8) -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == if c { y } else { x }; //~should_fail
//@ on_unwind_ens thread_token(t);
{
    //@ close u8_own(t, x);
    //@ close u8_own(t, y);
    let r = std::hint::select_unpredictable(c, x, y);
    //@ open u8_own(t, _);
    r
}

// The other value is gone.
unsafe fn both<T>(c: bool, x: T, y: T) -> T
//@ req thread_token(?t) &*& <T>.own(t, x) &*& <T>.own(t, y);
//@ ens thread_token(t) &*& <T>.own(t, x) &*& <T>.own(t, y); //~should_fail
//@ on_unwind_ens thread_token(t);
{
    std::hint::select_unpredictable(c, x, y)
}

struct Bomb {
    x: u8,
}

/*@
pred <Bomb>.own(t, bomb) = true;
@*/

impl Drop for Bomb {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& Bomb_full_borrow_content(t, self)();
    //@ ens thread_token(t) &*& (*self).x |-> ?_;
    //@ on_unwind_ens thread_token(t) &*& (*self).x |-> ?_;
    {
        //@ open Bomb_full_borrow_content(t, self)();
        //@ open Bomb_own(t, _);
        panic!();
    }
}

// The drop of the other value panics here.
unsafe fn never_panics(c: bool, x: Bomb, y: Bomb) -> Bomb
//@ req thread_token(?t) &*& <Bomb>.own(t, x) &*& <Bomb>.own(t, y);
//@ ens thread_token(t) &*& <Bomb>.own(t, result);
//@ on_unwind_ens false; //~should_fail
{
    std::hint::select_unpredictable(c, x, y)
}

// If that drop panics, the chosen value is dropped as well.
unsafe fn kept_on_unwind<T>(c: bool, x: T, y: T) -> T
//@ req thread_token(?t) &*& <T>.own(t, x) &*& <T>.own(t, y) &*& c == true;
//@ ens thread_token(t) &*& <T>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& <T>.own(t, x); //~should_fail
{
    std::hint::select_unpredictable(c, x, y)
}

unsafe fn consistent<T>(c: bool, x: T, y: T) -> T
//@ req thread_token(?t) &*& <T>.own(t, x) &*& <T>.own(t, y);
//@ ens false; //~should_fail
//@ on_unwind_ens thread_token(t);
{
    std::hint::select_unpredictable(c, x, y)
}

fn main() {}
