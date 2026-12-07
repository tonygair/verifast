// After an expected error, the assumptions of the fn that it is in must be gone. They stayed if there were several, and then `boom` verified.
#![allow(dead_code)]

pub struct Yes { x: i32 }
pub struct No { x: i32 }

unsafe fn first(a: i32)
//@ req typeid(Yes) == typeid(No) &*& a != 5 &*& a != 6 &*& a != 7;
//@ ens true;
{
    //@ assert a == 1; //~should_fail
}

unsafe fn boom()
//@ req true;
//@ ens typeid(Yes) == typeid(No); //~should_fail
{
}

fn main() {}
