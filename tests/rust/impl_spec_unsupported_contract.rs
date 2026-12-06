// The contract of `one` has a safety proof, and instantiating such a contract for an impl is not yet supported. An impl that
// defines `one` itself is then refused. It must not be left unchecked: this one contradicts what `generic` relies on.

pub struct S { x: u8 }

pub unsafe trait One {
    fn one() -> usize
    //@ req true;
    //@ ens result == 1;
    /*@
    safety_proof {
        let r = call();
        close usize_own(_t, r);
    }
    @*/
    { 1 }
}

unsafe impl One for S { //~should_fail
    fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    /*@
    safety_proof {
        let r = call();
        close usize_own(_t, r);
    }
    @*/
    { 0 }
}

unsafe fn generic<T: One>() -> usize
//@ req true;
//@ ens result == 1;
{
    T::one()
}

fn main() {}
