// An array built from N elements has exactly those elements (Array_elems_Array_of_elems).

// After converting a local array's element chunk back to the array, its elements are known.
unsafe fn round_trip(p: *mut [u8; 4])
//@ req (p as *u8)[..4] |-> ?elems;
//@ ens *p |-> ?a &*& Array_elems(a) == elems;
{
    //@ array_to_Array(p);
}

unsafe fn literal()
//@ req true;
//@ ens true;
{
    //@ assert Array_elems::<i32, 3>(Array_of_elems::<i32, 3>([10, 20, 30])) == [10, 20, 30];
}

// Only for a list of the array's length.
unsafe fn wrong_length()
//@ req true;
//@ ens true;
{
    //@ assert Array_elems::<i32, 3>(Array_of_elems::<i32, 3>([10, 20])) == [10, 20]; //~should_fail
}

fn main() {}
