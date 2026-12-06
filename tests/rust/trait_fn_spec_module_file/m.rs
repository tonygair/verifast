// The spec of a required function must be found also when the trait is not in the crate root's
// source file (it used to be parsed as a ghost declaration, which is a parse error).

pub trait Zero {
    unsafe fn zero() -> i32;
    //@ req true;
    //@ ens result == 0;
}

pub unsafe fn get<T: Zero>() -> i32
//@ req true;
//@ ens result == 0;
{
    T::zero()
}

pub unsafe fn get_wrong<T: Zero>() -> i32
//@ req true;
//@ ens result == 1; //~should_fail
{
    T::zero()
}
