// CONTROL, must verify today and after stage 3. The true Send/Sync facts about structs with and without a cell field
// (send_sync_obligations/unsafe_cell.rs `ok`): C is Send and not Sync; cell-free structs are Sync.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct C { v: UnsafeCell<u32> }
pub struct G<T> { v: T }
pub struct U { v: u32 }

/*@
lem ok()
    req true;
    ens is_Sync(typeid(C)) == false &*& is_Send(typeid(C)) == true &*& is_Sync(typeid(U)) == true &*& is_Sync(typeid(G<u32>)) == true;
{
}
@*/

fn main() {}
