// VeriFast's type of a closure leaves out the lifetimes of the items that it is in (see closure_impl_lifetime.rs). So its associated types must not
// depend on them: else `&'a u8` and `&'static u8` would be the same type (G200, G230, G357).

#![allow(dead_code)]

unsafe fn output<F: FnOnce() -> X, X>(f: *const F)
//@ req true;
//@ ens typeid(<F as std::ops::FnOnce<()>>::Output) == typeid(X);
{
}

unsafe fn output_of_ref<'x, F: FnOnce() -> &'x u8>(f: *const F)
//@ req true;
//@ ens typeid(<F as std::ops::FnOnce<()>>::Output) == typeid(&'x u8);
{
}

struct A<'a> { r: &'a u8 }
struct P<'a> { f: fn(&'a u8) }

// Two closures in one impl have different types.
impl<'a> A<'a> {
    unsafe fn two_closures()
    //@ req true;
    //@ ens true;
    {
        let c = || 1u8;
        output(&raw const c);
        let d = || 2u16;
        output(&raw const d);
        //@ assert typeid(<std_closure_<{closure 0}> as std::ops::FnOnce<()>>::Output) == typeid(u8);
        //@ assert typeid(<std_closure_<{closure 1}> as std::ops::FnOnce<()>>::Output) == typeid(u16);
        //@ assert typeid(u8) == typeid(u16); //~should_fail
    }
}

// The output mentions the impl's lifetime, or an early-bound one.
impl<'a> A<'a> {
    unsafe fn output_ref()
    //@ req true;
    //@ ens true;
    {
        let c = || -> &'a u8 { std::process::abort() };
        output_of_ref/*@::<'a, std_closure_<{closure 0}>>@*/(&raw const c); //~should_fail
    }

    unsafe fn output_self()
    //@ req true;
    //@ ens true;
    {
        let c = || -> Self { std::process::abort() };
        output(&raw const c); //~should_fail
    }

    unsafe fn output_fn_ptr()
    //@ req true;
    //@ ens true;
    {
        let c = || -> P<'a> { std::process::abort() };
        output(&raw const c); //~should_fail
    }
}

unsafe fn early<'a: 'a>()
//@ req true;
//@ ens true;
{
    let c = || -> &'a u8 { std::process::abort() };
    output_of_ref/*@::<'a, std_closure_<{closure 0}>>@*/(&raw const c); //~should_fail
}

// The same through another trait, whose associated type is the closure's output or parameter.
trait Out { type O; }
impl<X, F: Fn() -> X> Out for F { type O = X; }

unsafe fn out<F: Out<O = X>, X>(f: *const F)
//@ req true;
//@ ens typeid(<F as Out>::O) == typeid(X);
{
}

impl<'a> A<'a> {
    unsafe fn through_trait()
    //@ req true;
    //@ ens true;
    {
        let c = || -> &'a u8 { std::process::abort() };
        out(&raw const c); //~should_fail
    }

    unsafe fn through_trait_ok()
    //@ req true;
    //@ ens true;
    {
        let c = || 1u8;
        out(&raw const c);
    }
}

// Inside another type
impl<'a> A<'a> {
    unsafe fn in_result_of_closure()
    //@ req true;
    //@ ens true;
    {
        let c = || { || -> &'a u8 { std::process::abort() } };
        output(&raw const c); //~should_fail
    }
}

// Two impls whose self types differ only in the lifetimes inside a fn pointer type. Their fns, and so their closures, have similar paths.
trait Two {
    unsafe fn f();
    //@ req true;
    //@ ens true;
}

impl Two for for<'x> fn(&'x u8) {
    unsafe fn f()
    //@ req true;
    //@ ens typeid(<std_closure_<{closure 0}> as std::ops::FnOnce<()>>::Output) == typeid(u8);
    {
        let c = || 1u8;
        output(&raw const c);
    }
}

impl<'a> Two for fn(&'a u8) {
    unsafe fn f()
    //@ req true;
    //@ ens typeid(<std_closure_<{closure 0}> as std::ops::FnOnce<()>>::Output) == typeid(u8); //~should_fail
    {
        let c = || 2u16;
        output(&raw const c);
        //@ assert typeid(<std_closure_<{closure 0}> as std::ops::FnOnce<()>>::Output) == typeid(u16);
    }
}

fn main() {}
