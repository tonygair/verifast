// The associated types of the traits in std's spec file are Sized; a `?Sized` one of a crate trait, also one with the
// same name, is not known to be.

pub trait Iterator2 { type Item: ?Sized; }

fn takes_sized<X>(x: *mut X)
//@ req true;
//@ ens true;
{
}

fn std_item<I: Iterator>(p: *mut I::Item)
//@ req true;
//@ ens true;
{
    takes_sized::<I::Item>(p);
}

/*@

lem std_item_thin<I>(p: *<I as std::iter::Iterator>::Item)
    req true;
    ens (p as pointer).metadata == pointer_metadata_none;
{
}

lem crate_item_not_known_thin<I>(p: *<I as Iterator2>::Item)
    req true;
    ens (p as pointer).metadata == pointer_metadata_none; //~should_fail
{
}

lem items_of_two_types<I, J>()
    req true;
    ens typeid(<I as std::iter::Iterator>::Item) == typeid(<J as std::iter::Iterator>::Item); //~should_fail
{
}

lem consistent<I>(p: *<I as std::iter::Iterator>::Item)
    req true;
    ens false; //~should_fail
{
}

@*/

fn main() {}
