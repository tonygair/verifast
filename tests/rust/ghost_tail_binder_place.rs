// Attack 10 of the Part B plan: a mid-chain ghost command after a place (`v /*@ |x| .. @*/ .len()`) is refused by
// rewrite_check (PLACE_USED): with the tag, `v.VeriFast_ghost_tail_n()` would move or copy v, where `v.len()` uses the
// place. (Run with `!verifast`.)

unsafe fn f(v: &[u8]) -> usize
//@ req true;
//@ ens true;
{
    v /*@ |x| assert true; @*/ .len()
}

fn main() {}
