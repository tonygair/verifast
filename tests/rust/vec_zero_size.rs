// verifast_options{ignore_unwind_paths}

// The capacity of a Vec of elements of size 0 is usize::MAX, not at most isize::MAX (G308). So reserve(usize::MAX) returns.

unsafe fn reserve_unit()
//@ req true;
//@ ens true;
{
    let mut v: Vec<()> = Vec::new();
    v.reserve(0xffff_ffff_ffff_ffff);
    //@ assert false; //~should_fail
    std::process::abort();
}

// The same, if the size of the elements isn't known.
unsafe fn reserve_generic<T>()
//@ req true;
//@ ens true;
{
    let mut v: Vec<T> = Vec::new();
    v.reserve(0xffff_ffff_ffff_ffff);
    //@ assert false; //~should_fail
    std::process::abort();
}

unsafe fn capacity_unit()
//@ req true;
//@ ens true;
{
    let mut v: Vec<()> = Vec::new();
    v.reserve(1000);
    //@ assert std::vec::Vec(_, ?capacity, _);
    //@ assert 1000 <= capacity &*& capacity <= usize::MAX;
    std::process::abort();
}

// With elements that have a size, reserve(usize::MAX) panics.
unsafe fn reserve_u8()
//@ req true;
//@ ens true;
{
    let mut v: Vec<u8> = Vec::new();
    v.reserve(0xffff_ffff_ffff_ffff);
    //@ assert false;
}

fn main() {}
