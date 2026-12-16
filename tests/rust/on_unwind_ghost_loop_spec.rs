// Attack 17 of the Part C plan, loop-spec form: an `on_unwind` on a call in a loop with a loop spec (`req ..; ens ..;`).
// On this tree (156ffe53 line), a loop spec in a loop with an unwind path is refused with or without on_unwind ("Returning
// out of a requires-ensures loop is not yet supported"; the Ch8 fix 4e6401e8 that accepts it is not in this tree). This
// checks that the u<N> block of on_unwind does not crash find_blocks there and the program is refused, not proved.
// (Run with `!verifast`.)

/*@

pred Tok() = true;

@*/

unsafe fn may_panic_plain()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
}

unsafe fn in_loop(n: u8)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut i = 0;
    while i < n {
        /*@
        req true;
        ens true;
        @*/
        may_panic_plain() /*@ on_unwind { close Tok(); } @*/;
        i += 1;
    }
}

fn main() {}
