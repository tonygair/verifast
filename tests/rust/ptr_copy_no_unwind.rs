// ptr::copy does not unwind, in each of the four cases of its contract (no overlap, and an offset that is zero, positive or
// negative). Each inner `ens` of the contract has its own `on_unwind_ens false`: an inner `ens` replaces the contract's outer
// `ens`/`on_unwind_ens`, so without it a call could unwind and give back nothing. Run without -ignore_unwind_paths.

// Its contract allows an unwind (it has no on_unwind_ens).
unsafe fn may_unwind()
//@ req true;
//@ ens true;
{}

unsafe fn copy_apart(p: *mut u8)
//@ req p[..4] |-> ?vs;
//@ ens array_::<u8>(p, 4, _);
//@ on_unwind_ens false;
{
    //@ array_split(p, 2);
    //@ array_to_array_(p);
    //@ array_to_array_(p + 2);
    //@ close exists::<option<isize>>(none);
    std::ptr::copy(p, p.add(2), 2);
    //@ array__join(p);
}

unsafe fn copy_onto_itself(p: *mut u8)
//@ req p[..2] |-> ?vs;
//@ ens array_::<u8>(p, 2, _);
//@ on_unwind_ens false;
{
    //@ array_to_array_(p);
    //@ close exists::<option<isize>>(some(0));
    std::ptr::copy(p, p, 2);
}

unsafe fn shift_right_by_one(p: *mut u8)
//@ req p[..3] |-> ?vs;
//@ ens array_::<u8>(p, 3, _);
//@ on_unwind_ens false;
{
    //@ array_split(p, 2);
    //@ array_to_array_(p);
    //@ array_to_array_(p + 2);
    //@ close exists::<option<isize>>(some(1));
    std::ptr::copy(p, p.add(1), 2);
    //@ array__join(p);
}

unsafe fn shift_left_by_one(p: *mut u8)
//@ req p[..3] |-> ?vs;
//@ ens array_::<u8>(p, 3, _);
//@ on_unwind_ens false;
{
    //@ array_split(p, 1);
    //@ array_to_array_(p);
    //@ array_to_array_(p + 1);
    //@ close exists::<option<isize>>(some(-1));
    std::ptr::copy(p.add(1), p, 2);
    //@ array__join(p);
}

// The bytes come back on the path that returns.
unsafe fn copy_keeps_bytes(p: *mut u8)
//@ req p[..2] |-?-> ?bs &*& (p + 2)[..2] |-> _;
//@ ens p[..2] |-?-> bs &*& (p + 2)[..2] |-?-> bs;
//@ on_unwind_ens false;
{
    //@ close exists::<option<isize>>(none);
    std::ptr::copy(p, p.add(2), 2);
}

// Must fail: the change is about ptr::copy alone. A call that may unwind after it still may. (VeriFast names the
// on_unwind_ens line.)
unsafe fn copy_then_may_unwind(p: *mut u8)
//@ req p[..2] |-> ?vs;
//@ ens array_::<u8>(p, 2, _);
//@ on_unwind_ens false; //~should_fail
{
    //@ array_to_array_(p);
    //@ close exists::<option<isize>>(some(0));
    std::ptr::copy(p, p, 2);
    may_unwind();
}

// Must fail: overlapping regions can't use the case for regions that don't overlap (exists(none)), the one
// case that ptr::copy_nonoverlapping has. The source's first two bytes are not there as one chunk.
unsafe fn overlap_as_apart(p: *mut u8)
//@ req p[..3] |-> ?vs;
//@ ens array_::<u8>(p, 3, _);
//@ on_unwind_ens false;
{
    //@ array_split(p, 1);
    //@ array_to_array_(p);
    //@ array_to_array_(p + 1);
    //@ close exists::<option<isize>>(none);
    std::ptr::copy(p, p.add(1), 2); //~should_fail
    //@ array__join(p);
}

// Must fail: after a shift to the right, only the source bytes before the destination come back for the source.
unsafe fn shift_right_keeps_whole_source(p: *mut u8)
//@ req p[..3] |-> ?vs;
//@ ens array_::<u8>(p, 3, _);
//@ on_unwind_ens false;
{
    //@ array_split(p, 2);
    //@ array_to_array_(p);
    //@ array_to_array_(p + 2);
    //@ close exists::<option<isize>>(some(1));
    std::ptr::copy(p, p.add(1), 2);
    //@ assert array_::<u8>(p, 2, _); //~should_fail
    //@ array__join(p);
}

// Must fail: no unwind is promised for a function that does not say so; its caller's `on_unwind_ens false` still has to be proved.
unsafe fn caller_of_may_unwind(p: *mut u8)
//@ req p[..2] |-> ?vs;
//@ ens array_::<u8>(p, 2, _);
//@ on_unwind_ens false; //~should_fail
{
    copy_onto_itself(p);
    may_unwind();
}

fn main() {}
