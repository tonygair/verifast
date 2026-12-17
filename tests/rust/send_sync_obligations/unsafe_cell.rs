// SOUNDNESS (G284). In VeriFast, UnsafeCell<T> is the same type as T. That must not decide whether a struct is Sync.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct C { v: UnsafeCell<u32> }
pub struct OptionCell { v: Option<UnsafeCell<u32>> }
pub struct OptionU32 { v: Option<u32> }
pub struct G<T> { v: T }
pub struct H { g: G<UnsafeCell<u32>> }
pub struct U { v: u32 }

/*@
lem contradiction()
    req true;
    ens false; //~should_fail
{
    if is_Sync(typeid(C)) {} else {}
}

// OptionU32 is Sync. OptionCell is not.
lem not_sync()
    req true;
    ens is_Sync(typeid(OptionU32)) == false; //~should_fail
{
    if is_Sync(typeid(OptionCell)) {} else {}
    if is_Sync(typeid(OptionU32)) {} else {}
}

// H is not Sync.
lem sync()
    req true;
    ens is_Sync(typeid(H)) == true; //~should_fail
{
    if is_Sync(typeid(G<u32>)) {} else {}
    if is_Sync(typeid(H)) {} else {}
}

// What stays possible.
lem ok()
    req true;
    ens is_Sync(typeid(C)) == false &*& is_Send(typeid(C)) == true &*& is_Sync(typeid(U)) == true &*& is_Sync(typeid(G<u32>)) == true;
{
}
@*/

fn main() {}
