// Attack M02 (fix round; the same on the base): a ghost command in a `macro_rules!` body, with the macro used twice. Its tag
// is reached twice, but there is one ghost command. Before, an uncaught Failure ("No ghost command (left) on line N"); now an
// ordinary error at the tag that says why. (Run with a check of the reason.)

/*@
pred Tok() = true;
@*/

unsafe fn nop()
//@ req true;
//@ ens true;
{
}

unsafe fn f()
//@ req true;
//@ ens Tok() &*& Tok();
{
    macro_rules! m { () => { nop(); /*@ close Tok(); @*/ } }
    m!();
    m!();
}

fn main() {}
