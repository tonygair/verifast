// As impl_spec_self_types.rs, for more kinds of self type. Each impl returns 0 where its trait promises 1.
pub struct Q;
pub struct P;
pub trait Assoc { type A; }
impl Assoc for P { type A = Q; }

pub unsafe trait T1 {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl T1 for <P as Assoc>::A {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait T2 {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl T2 for std::option::Option<u8> {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait T3 {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl T3 for () {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait T4 {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl T4 for char {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

pub unsafe trait T5 {
    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1; //~should_fail
}
unsafe impl<X> T5 for std::vec::Vec<X> {
    unsafe fn one() -> usize
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

fn main() {}
