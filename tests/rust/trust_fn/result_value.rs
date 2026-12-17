// The generated contract says nothing about the value.
fn one() -> u8 { 1 }

unsafe fn call_one() -> u8
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t) &*& result == 1; //~should_fail
{
    one()
}

fn main() {}
