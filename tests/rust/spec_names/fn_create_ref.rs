// SOUNDNESS (G248): VeriFast adds a call of `create_ref` of its spec files for `&*p`. This fn counted as its implementation, so
// its contract was used there, and `f` seemed not to return.
unsafe fn create_ref<T>(x: *const T) -> *const T //~should_fail
//@ req true;
//@ ens false;
//@ on_unwind_ens false;
{
    loop {
        //@ inv true;
    }
}

unsafe fn f(p: *const u8)
//@ req true;
//@ ens false;
//@ on_unwind_ens false;
{
    let r = &*p;
}

fn main() {
    let x = 1u8;
    unsafe { f(&raw const x); }
}
