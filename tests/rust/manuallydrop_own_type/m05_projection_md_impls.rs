// SHOULD FAIL. Position: two impls, for ManuallyDrop<u8> (Out = u8) and for u8 (Out = u16). The projection for u8 is u16, not u8.
#![allow(dead_code)]
use std::mem::ManuallyDrop;

pub trait Tr { type Out; }
impl Tr for ManuallyDrop<u8> { type Out = u8; }
impl Tr for u8 { type Out = u16; }

/*@
lem md_proj()
    req true;
    ens typeid(<u8 as Tr>::Out) == typeid(u8);
{
}
@*/

fn main() {}
