// SOUNDNESS (G390). `upcast` to one type says nothing about `upcast` to another. The type arguments used to be missing in the logic, so all numbers were the same.

/*@

inductive One = one;

lem all_one(x: One, y: One)
    req true;
    ens x == y;
{
    match x { one => {} }
    match y { one => {} }
}

lem numbers()
    req true;
    ens true;
{
    upcast_usize(5);
    upcast_usize(6);
    all_one(upcast::<usize, One>(5), upcast::<usize, One>(6));
    assert false; //~should_fail
}

lem pointers(v: std::ptr::NonNull<u8>, w: std::ptr::NonNull<u8>)
    req true;
    ens true;
{
    std::ptr::NonNull_upcast::<u8, u8>(v);
    std::ptr::NonNull_upcast::<u8, u8>(w);
    all_one(upcast::<std::ptr::NonNull<u8>, One>(v), upcast::<std::ptr::NonNull<u8>, One>(w));
    assert v.as_ptr() == w.as_ptr(); //~should_fail
}

// Honest uses.

lem ok_usize(x: usize)
    req true;
    ens upcast::<usize, usize>(x) == x;
{
    upcast_usize(x);
}

lem ok_ref<'a0, 'a1, T>(x: &'a0 T)
    req lifetime_inclusion('a1, 'a0) == true;
    ens upcast::<&'a0 T, &'a1 T>(x) as *T == x as *T;
{
    ref_subtype::<'a0, 'a1, T>(x);
}

lem ok_in_memory<T0, T1>(p: *T0)
    req is_subtype_of::<T0, T1>() == true &*& *p |-> ?v;
    ens *p |-> v;
{
    points_to_upcast::<T0, T1>(p);
    points_to_downcast::<T0, T1>(p, v);
}

@*/

fn main() {}
