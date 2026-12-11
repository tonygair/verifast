// SOUNDNESS (G284), must fail. `Self` in ghost code of the body only (the contract does not name it).
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }

impl W<UnsafeCell<u8>> {
    pub unsafe fn f()
    //@ req true;
    //@ ens true;
    {
        //@ assert is_Sync(typeid(Self)) == true;
    }
}

fn main() {}
