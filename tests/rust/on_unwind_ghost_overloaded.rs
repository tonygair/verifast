// Review C5 / attack C02 (fix round, Part C): `V(2) + mkv() /*@ on_unwind { .. } @*/` with an overloaded `+`. Two calls end at
// that point, `mkv()` and the `add`. Before, the block went to the outermost (`add`), so mkv's unwind path ran without it.
// Now an `on_unwind` where more than one call ends is an ordinary error, with a message that says to put the call in a
// statement of its own. (Run with a check of the reason.)

/*@
pred Tok() = true;
@*/

pub struct V(u8);

impl std::ops::Add for V {
    type Output = V;
    fn add(self, other: V) -> V
    //@ req true;
    //@ ens true;
    //@ on_unwind_ens true;
    {
        V(0)
    }
}

unsafe fn mkv() -> V
//@ req true;
//@ ens true;
//@ on_unwind_ens Tok();
{
    V(1)
}

unsafe fn f() -> V
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    V(2) + mkv() /*@ on_unwind { open Tok(); } @*/
}

fn main() {}
