// MaybeUninit::uninit. Nothing is known about what it returns.

use std::mem::MaybeUninit;

enum Void {}

unsafe fn write_first() -> u8
//@ req true;
//@ ens result == 5;
{
    let mut m = MaybeUninit::<u8>::uninit();
    m.write(5);
    //@ std::mem::open_MaybeUninit(&m);
    let r = *(&raw const m as *const u8);
    //@ std::mem::close_MaybeUninit(&m);
    r
}

unsafe fn not_initialized()
//@ req true;
//@ ens true;
{
    let mut m = MaybeUninit::<u8>::uninit();
    let _p = &raw mut m;
    //@ assert m |-> ?v;
    //@ assert v.inner() != none; //~should_fail
}

unsafe fn read_too_early() -> u8
//@ req true;
//@ ens true;
{
    let mut m = MaybeUninit::<u8>::uninit();
    let p = &raw mut m;
    //@ std::mem::open_MaybeUninit(p);
    *(p as *const u8) //~should_fail
}

// Two of them need not be equal.
unsafe fn not_equal()
//@ req true;
//@ ens true;
{
    let mut a = MaybeUninit::<u8>::uninit();
    let mut b = MaybeUninit::<u8>::uninit();
    let _pa = &raw mut a;
    let _pb = &raw mut b;
    //@ assert a |-> ?va &*& b |-> ?vb;
    //@ assert va == vb; //~should_fail
}

// A type without values: Rust allows this call, so the code after it can be reached.
unsafe fn no_values()
//@ req true;
//@ ens true;
{
    let mut m = MaybeUninit::<Void>::uninit();
    let _p = &raw mut m;
    //@ assert false; //~should_fail
}

fn main() {}
