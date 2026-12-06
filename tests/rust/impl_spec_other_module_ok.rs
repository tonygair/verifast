// Control for impl_spec_other_module.rs: the impl keeps the trait's promise, and module b has no `good` of its own.
pub mod a {
    //@ fix good(x: u8) -> bool { x == 5 }

    pub unsafe trait S {
        unsafe fn next(&mut self) -> u8;
        //@ req *self |-> ?s0;
        //@ ens *self |-> ?s1 &*& good(result) == true;
    }
}

pub mod b {
    pub struct Good {
        n: u8,
    }

    unsafe impl crate::a::S for Good {
        unsafe fn next(&mut self) -> u8
        //@ req *self |-> ?s0;
        //@ ens *self |-> s0 &*& result == 5;
        {
            5
        }
    }
}

fn main() {}
