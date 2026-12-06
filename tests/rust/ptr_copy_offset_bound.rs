// ptr::copy's overlap cases (`exists(some(offset))`) require |offset| <= count. Without that bound, an offset
// larger than count (regions that do not overlap) gave a postcondition chunk whose length disagrees with its
// value list, from which a proof could derive false. A genuine overlap still verifies.

unsafe fn shift_right_by_one(p: *mut u8)
//@ req p[..3] |-> ?vs;
//@ ens array_::<u8>(p, 3, _);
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
{
    //@ array_split(p, 1);
    //@ array_to_array_(p);
    //@ array_to_array_(p + 1);
    //@ close exists::<option<isize>>(some(-1));
    std::ptr::copy(p.add(1), p, 2);
    //@ array__join(p);
}

unsafe fn positive_offset_beyond_count_derives_false(p: *mut u8)
//@ req p[..4] |-> ?vs;
//@ ens false;
{
    //@ array_split(p, 1);
    //@ array_to_array_(p);
    //@ array_to_array_(p + 1);
    //@ assert array_::<u8>(p, 1, ?bs);
    //@ close exists::<option<isize>>(some(3));
    std::ptr::copy(p, p.add(3), 1); //~should_fail
    // Without the bound, the call succeeded and the following proved false (array_(p, 3, take(3, bs)) with
    // length(bs) == 1); run with -allow_dead_code, since the end of the function is then unreachable.
    //@ assert array_::<u8>(p, 3, ?xs);
    /*@
    match bs {
        nil => {}
        cons(b0, bt) => {
            match bt {
                nil => {}
                cons(b1, bt1) => {}
            }
        }
    }
    @*/
}

// The negative-offset twin is in ptr_copy_offset_bound_neg.rs.

fn main() {}
