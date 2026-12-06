// ptr::copy's negative overlap case (`exists(some(offset))`, offset < 0) requires -offset <= count. Without
// that bound, an offset beyond count (regions that do not overlap) let a proof derive false.
// (Positive-offset twin and genuine overlaps: ptr_copy_offset_bound.rs.)

unsafe fn negative_offset_beyond_count_derives_false(p: *mut u8)
//@ req p[..4] |-> ?vs;
//@ ens false;
{
    //@ array_split(p, 3);
    //@ array_to_array_(p);
    //@ array_to_array_(p + 3);
    //@ assert array_::<u8>(p + 3, 1, ?bs);
    //@ close exists::<option<isize>>(some(-3));
    std::ptr::copy(p.add(3), p, 1); //~should_fail
    // Without the bound, the call succeeded and the following proved false (array_(p + 1, 3, drop(-2, bs)) with
    // length(bs) == 1); run with -allow_dead_code, since the end of the function is then unreachable.
    //@ assert array_::<u8>(p + 1, 3, ?xs);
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

fn main() {}
