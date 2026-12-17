// SOUNDNESS (G234): the tag of the ghost command, `crate::VeriFast_ghost_command();`, took the place of the value that is returned,
// so boom() was not called.

unsafe fn boom()
//@ req false;
//@ ens true;
{
    *(8 as *mut u8) = 1;
}

unsafe fn go()
//@ req true;
//@ ens true;
{
    return /*@ assert true; @*/ boom(); //~should_fail
}

fn main() {
    unsafe { go() }
}
