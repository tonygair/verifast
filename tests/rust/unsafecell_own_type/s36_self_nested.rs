// SHOULD FAIL. Source: G284 attack3 c08 (and send_sync_obligations/self_cell_inherent_fact.rs). Position: Self with the cell two levels down.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }

impl W<W<UnsafeCell<u8>>> {
    pub unsafe fn sync_fact()
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
    {}
}

fn main() {}
