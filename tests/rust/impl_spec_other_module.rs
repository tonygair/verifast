// A trait in module a, and an impl of it in module b. The names in the spec that the impl fn inherits are those of the
// TRAIT's module: `good` is a::good, also where b has a `good` of its own. (impl_spec_other_module_ok.rs: an impl that
// keeps the promise.)
pub mod a {
    //@ fix good(x: u8) -> bool { x == 5 }

    pub unsafe trait S {
        unsafe fn next(&mut self) -> u8;
        //@ req *self |-> ?s0;
        //@ ens *self |-> ?s1 &*& good(result) == true; //~should_fail
    }

    pub unsafe fn generic<T: S>(x: &mut T) -> u8
    //@ req *x |-> ?s0;
    //@ ens *x |-> ?s1 &*& result == 5;
    {
        x.next()
    }
}

pub mod b {
    //@ fix good(x: u8) -> bool { x == 7 }

    pub struct Bad {
        n: u8,
    }

    unsafe impl crate::a::S for Bad {
        unsafe fn next(&mut self) -> u8
        //@ req *self |-> ?s0;
        //@ ens *self |-> s0 &*& result == 7;
        {
            7
        }
    }
}

fn main() {}
