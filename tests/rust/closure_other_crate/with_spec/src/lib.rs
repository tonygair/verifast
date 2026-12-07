// SOUNDNESS (G277): a contract could mean a closure by its number. In a spec file, the same number means another closure: one of the
// client's. Now a number is not the identity of any closure, so these contracts cannot be proved. (The closures here had the numbers 0, 1
// and 2, in this order.)

/*@
fix closure_size<Id>() -> usize { std::mem::size_of::<std_opaque_closure_<Id, ()>>() }
@*/

pub unsafe fn stride(x: u8) -> usize
//@ req true;
//@ ens result == std::mem::size_of::<std_opaque_closure_<0, ()>>(); //~should_fail
{
    let c = move || { let _y = x; };
    let a = [c, c];
    let p = &raw const a[0] as usize;
    let q = &raw const a[1] as usize;
    q - p
}

// The number is the argument of a generic fixpoint.
pub unsafe fn stride_indirect(x: u8) -> usize
//@ req true;
//@ ens result == closure_size::<1>(); //~should_fail
{
    let c = move || { let _y = x; };
    let a = [c, c];
    let p = &raw const a[0] as usize;
    let q = &raw const a[1] as usize;
    q - p
}

unsafe fn out_u8<F: FnOnce() -> u8>(f: F)
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& typeid(<F as std::ops::FnOnce<()>>::Output) == typeid(u8);
{
}

// A closure whose body is verified
pub unsafe fn output()
//@ req thread_token(?t);
//@ ens thread_token(t) &*& typeid(<std_closure_<2> as std::ops::FnOnce<()>>::Output) == typeid(u8); //~should_fail
{
    //@ close_closure_own::<{closure 0}>(t);
    out_u8(|| 1u8);
}

// Controls: with `{closure 0}`, which a spec file cannot use, they can be proved.
pub unsafe fn stride_ok(x: u8) -> usize
//@ req true;
//@ ens result == closure_size::<{closure 0}>();
{
    let c = move || { let _y = x; };
    let a = [c, c];
    let p = &raw const a[0] as usize;
    let q = &raw const a[1] as usize;
    q - p
}

pub unsafe fn output_ok()
//@ req thread_token(?t);
//@ ens thread_token(t) &*& typeid(<std_closure_<{closure 0}> as std::ops::FnOnce<()>>::Output) == typeid(u8);
{
    //@ close_closure_own::<{closure 0}>(t);
    out_u8(|| 1u8);
}
