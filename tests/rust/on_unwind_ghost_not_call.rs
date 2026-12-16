// Attack 16 of the Part C plan: an `on_unwind` after an expression that is not a call (`x + 1`) is taken by no call. It is a
// hard error from the exporter, never silently dropped. (Run with `!verifast`.)

unsafe fn f(x: u8) -> u8
//@ req x < 255;
//@ ens true;
//@ on_unwind_ens true;
{
    x + 1 /*@ on_unwind { assert false; } @*/
}

fn main() {}
