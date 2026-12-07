// Different fn pointer types have different typeids (G266, G313, G357). When all of them had one typeid, a trait with two impls gave one
// projection two values, and each of the first fns was verified.
#![allow(dead_code)]

pub trait Tr<A: ?Sized> { type Out; }
pub struct P<T> { t: T }

unsafe fn inputs<F: Tr<fn(u8), Out = u8> + Tr<fn(u16), Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn number_of_inputs<F: Tr<fn(u8), Out = u8> + Tr<fn(u8, u8), Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn output<F: Tr<fn() -> u8, Out = u8> + Tr<fn() -> u16, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn abi<F: Tr<fn(), Out = u8> + Tr<extern "C" fn(), Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn safety<F: Tr<fn(), Out = u8> + Tr<unsafe fn(), Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn variadic<F: Tr<unsafe extern "C" fn(u8), Out = u8> + Tr<unsafe extern "C" fn(u8, ...), Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn in_struct<F: Tr<P<fn(u8)>, Out = u8> + Tr<P<fn(u16)>, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn bound_lifetime<F: Tr<for<'x> fn(&'x u8), Out = u8> + Tr<fn(&'static u8), Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn bound_lifetimes<F: Tr<for<'x> fn(&'x u8, &'x u8), Out = u8> + Tr<for<'x, 'y> fn(&'x u8, &'y u8), Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn binders<F: Tr<for<'x> fn(fn(&'x u8)), Out = u8> + Tr<fn(for<'x> fn(&'x u8)), Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn free_lifetimes<'a, 'b, F: Tr<fn(&'a u8), Out = &'a u8> + Tr<fn(&'b u8), Out = &'b u8>>()
//@ req true;
//@ ens typeid(&'a u8) == typeid(&'b u8); //~should_fail
{
}

// The same type, written in two ways, is one type.

//@ pred is<T>(id: *_) = id == typeid(T);

unsafe fn make<T>()
//@ req true;
//@ ens is::<T>(typeid(T));
//@ on_unwind_ens false;
{
    //@ close is::<T>(typeid(T));
}

unsafe fn take<T>()
//@ req is::<T>(_);
//@ ens true;
//@ on_unwind_ens false;
{
    //@ open is::<T>(_);
}

unsafe fn order_of_binder()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    make::<for<'x, 'y> fn(&'x u8, &'y u8)>();
    take::<for<'x, 'y> fn(&'y u8, &'x u8)>();
}

unsafe fn unit_output()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    make::<fn(u8)>();
    take::<fn(u8) -> ()>();
}

unsafe fn other_type()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    make::<fn(u8)>();
    take::<fn(u16)>(); //~should_fail
}

// 'a is erased in the body, so VeriFast infers it. It must not become 'x.
unsafe fn erased_lifetime<'a>()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    make::<for<'x> fn(&'x u8, &'a u8)>();
    take::<for<'x> fn(&'a u8, &'x u8)>(); //~should_fail
}

unsafe fn size<T>(p: *const T) -> usize
//@ req true;
//@ ens result == std::mem::size_of::<T>();
//@ on_unwind_ens false;
{
    std::mem::size_of::<T>()
}

unsafe fn sizes(p: *const fn(u8), q: *const extern "C" fn() -> u16)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let m = size(p);
    let n = size(q);
    //@ assert m == n;
}

fn main() {}
