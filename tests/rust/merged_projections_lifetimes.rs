// The check of trait bounds on types that VeriFast does not tell apart (G133) ignores lifetimes, also in where-clauses.

#![allow(dead_code)]

pub trait Sup { type Item; }
pub trait Sub1: Sup {}
pub trait Sub2: Sup {}

pub struct It<'a, T> { r: &'a T }
impl<'a, T> Sup for It<'a, T> { type Item = &'a T; }
impl<'a, T> Sub1 for It<'a, T> {}
impl<'a, T> Sub2 for It<'a, T> {}

unsafe fn need<S: Sup>()
//@ req true;
//@ ens true;
{
}

// `Self: Sup` follows from both where-clauses, as in the standard library's fns with
// `where Self: Sized + ExactSizeIterator + DoubleEndedIterator`.
impl<'a, T> It<'a, T> {
    unsafe fn two(&self) where Self: Sub1 + Sub2
    //@ req true;
    //@ ens true;
    {
        need::<Self>();
    }
}

unsafe fn need_iterator<I: Iterator>()
//@ req true;
//@ ens true;
{
}

unsafe fn iter<'a, T: 'a>() where std::slice::Iter<'a, T>: ExactSizeIterator + DoubleEndedIterator
//@ req true;
//@ ens true;
{
    need_iterator::<std::slice::Iter<'a, T>>();
}

// Lifetimes do not hide that VeriFast does not tell two types apart.
pub trait Tr { type A; }
impl<'a, T> Tr for (&'a T, *const T) { type A = u8; }
impl<'a, T> Tr for (&'a T, *mut T) { type A = u16; }

unsafe fn need_tr<F: Tr>()
//@ req true;
//@ ens true;
{
}

unsafe fn merged<'a, T: 'a>()
//@ req true;
//@ ens true;
{
    need_tr::<(&'a T, *const T)>(); //~should_fail
}

unsafe fn merged_where<'a, 'b, T: 'a + 'b>() where (&'a T, *const T): Tr, (&'b T, *mut T): Tr
//@ req true;
//@ ens true;
{
    need_tr::<(&'a T, *const T)>(); //~should_fail
}

fn main() {}
