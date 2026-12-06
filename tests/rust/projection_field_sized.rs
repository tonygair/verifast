// A struct whose field type is a projection on a trait's associated type is Sized when the associated type
// is (associated types are Sized unless declared `?Sized`). A `?Sized` associated type is still treated as not
// known to be Sized.

pub unsafe trait Prim: Sized + Copy {
    type Storage;
}

unsafe impl Prim for u8 {
    type Storage = u8;
}

pub struct S<T: Prim> {
    v: T::Storage,
}

pub trait Unsized {
    type Storage: ?Sized;
}

impl Unsized for u8 {
    type Storage = u8;
}

pub struct U<T: Unsized> {
    n: u8,
    v: T::Storage,
}

fn takes_sized<X>(x: *mut X)
//@ req true;
//@ ens true;
{
}

fn caller(p: *mut S<u8>)
//@ req true;
//@ ens true;
{
    takes_sized::<S<u8>>(p);
}

fn caller_unsized(p: *mut U<u8>)
//@ req true;
//@ ens true;
{
    takes_sized::<U<u8>>(p); //~should_fail
}

fn main() {}
