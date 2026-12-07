// SOUNDNESS (G410): ghost declarations in a program say nothing about the associated types of real traits, whatever their names are.

pub trait Tr { type A: ?Sized; }
pub struct X;
impl Tr for X { type A = [u8]; }
//@ fix Tr::A_sized() -> bool;

fn thin<T: Tr>(p: *const T::A)
//@ req true;
//@ ens (p as pointer).metadata == pointer_metadata_none; //~should_fail
{
}

// The names that belong to std's Iterator, in another module.
pub mod m {
    /*@
    fix std::iter::Iterator::Item_typeid<T>() -> *_ { typeid(u64) }
    fix std::iter::Iterator::Item_sized() -> bool;
    @*/

    pub fn size<F: Iterator>() {
        if core::mem::size_of::<<F as Iterator>::Item>() != 8 {
            //@ assert false; //~should_fail
        }
    }
}

// Twin: the size that the real Item has.
fn size_of_item() {
    if core::mem::size_of::<<std::ops::Range<u64> as Iterator>::Item>() != 8 {
        //@ assert false;
    }
}

fn main() {}
