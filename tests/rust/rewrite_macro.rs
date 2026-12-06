// SOUNDNESS (G234): for rustc, the argument of m! is empty. For VeriFast, the tag of the ghost command is in it.

macro_rules! m {
    () => { *(8 as *mut u8) = 1; };
    ($($t:tt)+) => { $($t)+ };
}

unsafe fn go()
//@ req true;
//@ ens true;
{
    m! {
        /*@ assert true; @*/ //~should_fail
    }
}

fn main() {
    unsafe { go() }
}
