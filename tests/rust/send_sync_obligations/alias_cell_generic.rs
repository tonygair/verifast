// SOUNDNESS (G284), must fail. A generic alias that puts the cell around its parameter: G<u8> was W<u8> in ghost code.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }
pub type G<T> = W<UnsafeCell<T>>;

/*@
lem gen_alias()
    req true;
    ens is_Sync(typeid(G<u8>)) == true;
{
}
@*/

fn main() {}
