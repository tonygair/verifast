// An impl fn's explicit spec is checked against the spec it inherits from the trait fn, also if the impl is in a module.
// Generic code relies on the trait fn's spec, so accepting Bad's impl would be unsound: `generic` would prove that
// Bad's `next` returns 5. (Good's impl and the direct call are in impl_spec_generic_self.rs.)

pub mod m {
    pub unsafe trait S<'a> {
        unsafe fn next(&mut self) -> u8;
        //@ req *self |-> ?s0;
        //@ ens *self |-> ?s1 &*& result == 5; //~should_fail
    }

    pub struct Bad<'a> {
        n: u8,
        h: &'a u8,
    }

    unsafe impl<'a> S<'a> for Bad<'a> {
        unsafe fn next(&mut self) -> u8
        //@ req *self |-> ?s0;
        //@ ens *self |-> s0 &*& result == 7;
        {
            7
        }
    }

    unsafe fn generic<'a, T: S<'a>>(x: &mut T) -> u8
    //@ req *x |-> ?s0;
    //@ ens *x |-> ?s1 &*& result == 5;
    {
        x.next()
    }
}

fn main() {}
