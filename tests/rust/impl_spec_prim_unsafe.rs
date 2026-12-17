// Found by the smallsort proof: as impl_spec_blanket_unsafe.rs, for an impl for a primitive type.
trait Zero {
    unsafe fn zero() -> usize;
    //@ req true;
    //@ ens result == 0; //~should_fail
}

impl Zero for u8 {
    unsafe fn zero() -> usize
    //@ req true;
    //@ ens result == 1;
    {
        1
    }
}

unsafe fn caller<T: Zero>() -> usize
//@ req true;
//@ ens result == 0;
{
    <T as Zero>::zero()
}

unsafe fn concrete() -> usize
//@ req true;
//@ ens result == 0;
{
    caller::<u8>()
}

fn main() {}
