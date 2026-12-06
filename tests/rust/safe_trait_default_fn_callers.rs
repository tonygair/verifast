// As safe_trait_fn_spec_callers.rs, for a safe DEFAULT method, overridden by an impl that keeps the same `req false`. Safe code can call
// both, so both are refused.
pub trait Tr {
    fn f(&self)
    //@ req false; //~should_fail
    //@ ens true;
    {
    }
}

pub struct S;

impl Tr for S {
    fn f(&self) //~should_fail
    //@ req false;
    //@ ens true;
    {
        unsafe { *(1000usize as *mut u8) = 0; }
    }
}

fn main() {}
