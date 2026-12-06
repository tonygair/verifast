// SOUNDNESS (G224): the generic arguments that ghost code gives for a call replaced the real ones, so this call of sz::<u8> was
// checked as sz::<u16>. They may differ from the real ones in their lifetimes only.

#![allow(dead_code)]

struct Pair<A, B> { a: A, b: B }

unsafe fn sz<B>() -> usize
//@ req true;
//@ ens result == std::mem::size_of::<B>();
{
    std::mem::size_of::<B>()
}

unsafe fn len<T, const N: usize>(_p: *const [T; N]) -> usize
//@ req true;
//@ ens result == int_of_const(typeid(N));
//@ assume_correct
{
    N
}

unsafe fn same<'a, T>(x: &'a T) -> &'a T
//@ req true;
//@ ens result == x;
{
    x
}

unsafe fn right<T>(p: *const [u8; 2])
//@ req true;
//@ ens true;
{
    sz::<u8>/*@::<u8>@*/();
    sz::<T>/*@::<T>@*/();
    sz::<Pair<T, *const [u16]>>/*@::<Pair<T, *const [u16]>>@*/();
    sz::<&'static (u8, bool)>/*@::<&'static (u8, bool)>@*/();
    len::<u8, 2>/*@::<u8, 2>@*/(p);
    len::<u8, 2>/*@::<_, 2>@*/(p);
}

unsafe fn lifetime<'a>(x: &'a u8)
//@ req true;
//@ ens true;
{
    same/*@::<u8, 'a>@*/(x);
}

unsafe fn wrong_type()
//@ req true;
//@ ens true;
{
    sz::<u8>/*@::<u16>@*/(); //~should_fail
}

unsafe fn wrong_tparam<T, U>()
//@ req true;
//@ ens true;
{
    sz::<T>/*@::<U>@*/(); //~should_fail
}

unsafe fn wrong_inner<T>()
//@ req true;
//@ ens true;
{
    sz::<Pair<u8, T>>/*@::<Pair<T, u8>>@*/(); //~should_fail
}

unsafe fn wrong_mutability()
//@ req true;
//@ ens true;
{
    sz::<&'static u8>/*@::<&'static mut u8>@*/(); //~should_fail
}

unsafe fn wrong_const(p: *const [u8; 2])
//@ req true;
//@ ens true;
{
    len::<u8, 2>/*@::<u8, 3>@*/(p); //~should_fail
}

unsafe fn lifetime_for_type()
//@ req true;
//@ ens true;
{
    sz::<u8>/*@::<'static>@*/(); //~should_fail
}

fn main() {}
