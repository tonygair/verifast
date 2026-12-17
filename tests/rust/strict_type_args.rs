// The type arguments of a predicate must be the same types, not just pointer types that can be cast to one another (G250). Before G250,
// a chunk fact::<*const &'static u8, u8>() was also a chunk fact::<*const *const u8, u8>(), and so on, and this proved false.

#![allow(dead_code)]

pub trait Tr { type A; }
impl Tr for *const &'static u8 { type A = u8; }
impl Tr for *const *const u8 { type A = u16; }

/*@

pred fact<F, X>() = typeid(<F as Tr>::A) == typeid(X);

pred is<T>(id: *_) = id == typeid(T);

pred_ctor is_ctor<T>(id: *_)() = id == typeid(T);

@*/

// Without the line that should fail, this would be verified.
unsafe fn boom()
//@ req true;
//@ ens false;
{
    //@ close fact::<*const &'static u8, u8>();
    //@ open fact::<*const *const u8, u8>(); //~should_fail
    //@ assert typeid(u8) == typeid(u16);
    //@ assert std::mem::size_of::<u8>() == std::mem::size_of::<u16>();
}

// All of these would be verified too.

unsafe fn ref_and_ptr<T>()
//@ req is::<*&'static T>(?id);
//@ ens is::<**T>(id); //~should_fail
{
}

unsafe fn shared_and_mutable<T>()
//@ req is::<*&'static T>(?id);
//@ ens is::<*&'static mut T>(id); //~should_fail
{
}

unsafe fn lifetimes<'a, 'b, T>()
//@ req is::<*&'a T>(?id);
//@ ens is::<*&'b T>(id); //~should_fail
{
}

unsafe fn static_lifetime<'a, T>()
//@ req is::<*&'a T>(?id);
//@ ens is::<*&'static T>(id); //~should_fail
{
}

pub struct S<'a, T> { r: &'a T }

unsafe fn struct_lifetimes<'a, 'b, T>()
//@ req is::<*S<'a, T>>(?id);
//@ ens is::<*S<'b, T>>(id); //~should_fail
{
}

unsafe fn nested<T>()
//@ req is::<***T>(?id);
//@ ens is::<**&'static T>(id); //~should_fail
{
}

unsafe fn in_tuple<T>()
//@ req is::<(u8, *&'static T)>(?id);
//@ ens is::<(u8, **T)>(id); //~should_fail
{
}

unsafe fn slices<T>()
//@ req is::<*[&'static T]>(?id);
//@ ens is::<*[&'static mut T]>(id); //~should_fail
{
}

unsafe fn slice_of_ptrs<T>()
//@ req is::<*[*&'static T]>(?id);
//@ ens is::<*[**T]>(id); //~should_fail
{
}

unsafe fn untyped<T>()
//@ req is::<*T>(?id);
//@ ens is::<*_>(id); //~should_fail
{
}

unsafe fn from_untyped<T>()
//@ req is::<*_>(?id);
//@ ens is::<*T>(id); //~should_fail
{
}

// VeriFast already told these apart.
unsafe fn pointees()
//@ req is::<*u8>(?id);
//@ ens is::<*u16>(id); //~should_fail
{
}

// The type argument F is a fn pointer type.
unsafe fn give<F>(f: *const F)
//@ req true;
//@ ens is::<F>(typeid(F));
//@ on_unwind_ens false;
{
    //@ close is::<F>(typeid(F));
}

unsafe fn fn_ptr(f: *const fn() -> u8)
//@ req true;
//@ ens is::<*u8>(_); //~should_fail
//@ on_unwind_ens false;
{
    give(f);
}

// Points-to chunks: the memory at p holds an `&'static u8`, which says more than that it holds a pointer.
unsafe fn points_to(p: *const *const &'static u8)
//@ req *p |-> ?v;
//@ ens *(p as ***u8) |-> v as **u8; //~should_fail
{
}

// The same types match.

unsafe fn const_and_mut(p: *const *const u8, q: *mut *mut u8)
//@ req *p |-> ?v &*& *q |-> ?w;
//@ ens *(p as **u8) |-> v &*& *(q as **u8) |-> w;
//@ on_unwind_ens false;
{
    let _a = *p;
    let _b = *(q as *const *const u8);
}

unsafe fn same_types<'a, T>()
//@ req is::<*&'a T>(?id) &*& is::<**T>(?id2) &*& is::<*[&'static T]>(?id3) &*& is::<*S<'a, T>>(?id4);
//@ ens is::<*&'a T>(id) &*& is::<**T>(id2) &*& is::<*[&'static T]>(id3) &*& is::<*S<'a, T>>(id4);
{
}

// Predicate values were not affected: they are compared as terms, with the typeids of their type arguments.
unsafe fn pred_ctors<T>()
//@ req is_ctor::<*&'static T>(typeid(u8))();
//@ ens is_ctor::<**T>(typeid(u8))(); //~should_fail
{
}

fn main() {}
