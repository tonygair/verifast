// ATTACK w2: a trait method named `..__VeriFast_wrapper` whose DEFAULT body is passthrough, and an impl (for a std type, so
// the call's generic arguments name no type of this crate) whose body hands the closure to a function of this crate (`sink`,
// the builder's own must-fail case). The call `<u8 as Find>::find__VeriFast_wrapper` names the trait item, whose def path is
// that of the default body: is the passthrough check made on the body that does not run?
#![allow(dead_code)]

unsafe fn sink<P>(p: P)
//@ req true;
//@ ens true;
{
    std::mem::forget(p);
}

trait Find {
    unsafe fn find__VeriFast_wrapper<'k, P: FnMut(&'k u8) -> bool>(p: P)
    //@ req true;
    //@ ens true;
    {
        std::mem::forget(p);
    }
}

impl Find for u8 {
    unsafe fn find__VeriFast_wrapper<'k, P: FnMut(&'k u8) -> bool>(p: P)
    //@ req true;
    //@ ens true;
    {
        sink(p);
    }
}

unsafe fn attack<'a>(_s: &'a [u8])
//@ req thread_token(?t) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    <u8 as Find>::find__VeriFast_wrapper/*@::<u8, 'a, std_closure_<{closure 0}>>@*/(|c: &'a u8| *c != b'9'); //~should_fail
}

// Control: through a plain-named trait method, refused.
trait Plain {
    unsafe fn find<'k, P: FnMut(&'k u8) -> bool>(p: P)
    //@ req true;
    //@ ens true;
    {
        std::mem::forget(p);
    }
}
impl Plain for u8 {}

unsafe fn control<'a>(_s: &'a [u8])
//@ req thread_token(?t) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    <u8 as Plain>::find/*@::<u8, 'a, std_closure_<{closure 0}>>@*/(|c: &'a u8| *c != b'9'); //~should_fail
}

fn main() {}
