// SOUNDNESS (G415): a where-clause `for<'a> F: Tr<(&'a u8, &'b u8)>` holds for every 'a but only for one 'b, also if both have the same name. In a
// `macro` item, the macro's own 'a and the caller's 'a are different lifetimes.
#![feature(decl_macro)]

pub trait Tr<X> { type Out; }

macro clause($name:ident, $a:lifetime) {
    unsafe fn $name<$a, 'c, X, F>() where F: for<'a> Tr<(&'a u8, &$a u8), Out = X>
    //@ req true;
    //@ ens typeid(<F as Tr<(&'static u8, &'c u8)>>::Out) == typeid(X); //~should_fail
    {
    }
}

clause!(same_name, 'a);

// Twins: the clause at the lifetime that it is about, and at any one in the other place.
unsafe fn at_b<'b, 'c, X, F>() where F: for<'a> Tr<(&'a u8, &'b u8), Out = X>
//@ req true;
//@ ens typeid(<F as Tr<(&'static u8, &'b u8)>>::Out) == typeid(X) && typeid(<F as Tr<(&'c u8, &'b u8)>>::Out) == typeid(X);
{
}

unsafe fn elided<'b, 'c, U, F>() where F: FnOnce(&u8, &'b u8) -> U
//@ req true;
//@ ens typeid(<F as std::ops::FnOnce<(&'c u8, &'b u8)>>::Output) == typeid(U);
{
}

unsafe fn both<'c, 'd, U, F>() where F: for<'a, 'b> FnOnce(&'a u8, &'b u8) -> U
//@ req true;
//@ ens typeid(<F as std::ops::FnOnce<(&'c u8, &'d u8)>>::Output) == typeid(U);
{
}

fn main() {}
