// SOUNDNESS (G248): in a module, and where they were imported, fns with the names of pure functions that VeriFast uses in the
// code of fn bodies took the place of these.
mod m {
    pub unsafe fn returning<T>(x: T) -> u8
    //@ req true;
    //@ ens false;
    //@ on_unwind_ens false;
    {
        loop {
            //@ inv true;
        }
    }

    pub unsafe fn f() -> u8
    //@ req true;
    //@ ens false; //~should_fail
    //@ on_unwind_ens false;
    {
        5
    }

    // Calls of such fns themselves are fine.
    pub unsafe fn call() -> u8
    //@ req true;
    //@ ens false;
    //@ on_unwind_ens false;
    {
        returning(5)
    }
}

mod n {
    use super::m::returning;

    pub unsafe fn f() -> u8
    //@ req true;
    //@ ens false; //~should_fail
    //@ on_unwind_ens false;
    {
        5
    }
}

fn main() {}
