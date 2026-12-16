// An `on_unwind` after a call that VeriFast models as one that cannot unwind (here `<[T]>::len`, which the translator
// turns into `ptr_len`): its ghost steps would never run, so it is refused (a static error), not dropped. (Run with
// `!verifast`.)

unsafe fn f(xs: &[u8]) -> usize
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    xs.len() /*@ on_unwind { assert false; } @*/
}

fn main() {}
