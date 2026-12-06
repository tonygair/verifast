// Opening and closing the points-to chunk of a struct with an array field gives the same struct value back:
// an array is determined by its elements (Array_of_elems_Array_elems in bin/rust/prelude_core.rsspec).

struct S { a: [u8; 4], n: u8 }

unsafe fn round_trip(s: *mut S)
//@ req *s |-> ?v;
//@ ens *s |-> v;
{
    //@ open_points_to(s);
    //@ close_points_to(s);
}

unsafe fn array_round_trip(p: *mut [u8; 4])
//@ req *p |-> ?a;
//@ ens *p |-> a;
{
    //@ Array_to_array(p);
    //@ array_to_Array(p);
}

// The struct value is unchanged, so its fields are too.
unsafe fn round_trip_wrong(s: *mut S)
//@ req *s |-> ?v;
//@ ens *s |-> ?w &*& w.n == v.n + 1; //~should_fail
{
    //@ open_points_to(s);
    //@ close_points_to(s);
}

fn main() {}
