// Found by the smallsort proof: the explicit spec of an unsafe fn of a blanket impl was not checked against the trait fn's spec. The body
// runs and returns 1; the trait fn's spec, and so `caller`'s, says 0; and `main` would reach `unreachable_unchecked`.
trait Zero {
    unsafe fn zero() -> usize;
    //@ req true;
    //@ ens result == 0; //~should_fail
}

impl<T> Zero for T {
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

fn main() {
    let x = unsafe { caller::<u8>() };
    if x != 0 {
        unsafe { std::hint::unreachable_unchecked(); }
    }
}
