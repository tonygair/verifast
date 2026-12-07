// SOUNDNESS (G415): the unnamed lifetime in `FnOnce(&u8, ..)` was called '__17 here, and the fn's own lifetime has that name too.
#![allow(dead_code)]

unsafe fn conv<'__17, 'c, U, F>(c: &'c u8) where F: FnOnce(&u8, &'__17 u8) -> U
//@ req true;
//@ ens typeid(<F as std::ops::FnOnce<(&'static u8, &'c u8)>>::Output) == typeid(U); //~should_fail
{
}

fn main() {}
