// All elements of an array of zero-sized elements have the same address. So the points-to chunks of two of them can be
// merged into one with fraction 2, and `points_to_limits` must not say that a fraction is at most 1 for such types.

/*@

// For types that are not zero-sized the bound still holds.
lem sized_ok<T>(p: *T)
    req points_to_::<T>(p, _) &*& points_to_::<T>(p, _) &*& 0 < std::mem::size_of::<T>();
    ens false;
{
    merge_fractions points_to_::<T>(p, _);
    points_to__limits::<T>(p);
}

lem two_zsts<T>(p: *T)
    req array::<T>(p, 2, ?vs) &*& std::mem::size_of::<T>() == 0;
    ens false; //~should_fail
{
    open array::<T>(p, 2, vs);
    open array::<T>(p + 1, 1, _);
    open points_to::<T>(p, _);
    open points_to::<T>(p + 1, _);
    merge_fractions points_to_::<T>(p, _);
    points_to__limits::<T>(p);
    leak points_to_::<T>(p, _);
    leak array::<T>(_, _, _);
}

lem two_zsts_initialized<T>(p: *T)
    req *p |-> ?v &*& *p |-> ?w &*& std::mem::size_of::<T>() == 0;
    ens false; //~should_fail
{
    merge_fractions points_to::<T>(p, _);
    points_to_limits::<T>(p);
    leak *p |-> _;
}

@*/

fn main() {}
