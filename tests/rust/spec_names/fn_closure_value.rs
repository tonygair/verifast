// SOUNDNESS (G248): as fn_create_ref.rs, with the function that VeriFast uses for the creation of a closure that it does not verify.
unsafe fn std_opaque_closure_value_<T>() -> T //~should_fail
//@ req true;
//@ ens false;
//@ on_unwind_ens false;
{
    loop {
        //@ inv true;
    }
}

unsafe fn f()
//@ req true;
//@ ens false;
//@ on_unwind_ens false;
{
    let x = 1u8;
    let g = move || x;
}

fn main() {}
