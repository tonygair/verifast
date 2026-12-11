// VeriFast's type of a closure is a number for its path, without the generic arguments of the fn that contains it. So a closure's
// output type must not depend on these (G133, G230).

#![allow(dead_code)]

unsafe fn out<'a, F: FnOnce() -> &'a u8>(f: *const F)
//@ req true;
//@ ens typeid(<F as std::ops::FnOnce<()>>::Output) == typeid(&'a u8);
{
}

// Without the line that should fail, this would be verified for every 'a, and then all lifetimes would be equal.
unsafe fn learn<'a>()
//@ req true;
//@ ens typeid(<std_closure_<{closure 0}> as std::ops::FnOnce<()>>::Output) == typeid(&'a u8);
{
    let c = || -> &'a u8 { std::process::abort() };
    out/*@::<'a, std_closure_<{closure 0}>>@*/(&raw const c); //~should_fail
}

unsafe fn all_lifetimes_equal<'a>()
//@ req true;
//@ ens typeid(&'a u8) == typeid(&'static u8);
{
    learn/*@::<'a>@*/();
    learn/*@::<'static>@*/();
}

unsafe fn call<F: FnOnce(&u8) -> bool>(f: *const F)
//@ req true;
//@ ens true;
{
}

unsafe fn out_u8<F: FnOnce() -> u8>(f: *const F)
//@ req true;
//@ ens typeid(<F as std::ops::FnOnce<()>>::Output) == typeid(u8);
{
}

// The output type does not mention a lifetime. But the argument does, so the closure may not be passed at all
// (closure_dead_lifetime/full_chain.rs): its contract gives its body a token for that lifetime that no caller provides.
unsafe fn no_lifetime_in_output<'a>(x: &'a u8)
//@ req true;
//@ ens true;
{
    let c = |_y: &u8| true;
    call(&raw const c); //~should_fail
}

unsafe fn no_lifetime<'a>(x: &'a u8)
//@ req true;
//@ ens true;
{
    let d = || 1u8;
    out_u8(&raw const d);
}

// VeriFast tells `()` and a closure apart.
pub trait Tr { type A; }
impl Tr for () { type A = u8; }
impl<F: FnOnce() -> bool> Tr for F { type A = u16; }

unsafe fn learn8<F: Tr<A = u8>>(f: *const F)
//@ req true;
//@ ens typeid(<F as Tr>::A) == typeid(u8);
{
}

unsafe fn learn16<F: Tr<A = u16>>(f: *const F)
//@ req true;
//@ ens typeid(<F as Tr>::A) == typeid(u16);
{
}

unsafe fn closure_and_unit()
//@ req true;
//@ ens true;
{
    let u = ();
    learn8(&raw const u);
    let c = || true;
    learn16(&raw const c);
    //@ assert typeid(u8) == typeid(u16); //~should_fail
}

fn main() {}
