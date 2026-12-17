// SOUNDNESS (G234): for rustc, the attribute removes `let x = 1;`. For VeriFast, it removed the tag of the ghost command.

unsafe fn go()
//@ req true;
//@ ens true;
{
    let x: i32 = 0;
    #[cfg(any())]
    /*@ assert true; @*/ //~should_fail
    let x: i32 = 1;
    if x == 0 {
        *(8 as *mut u8) = 1;
    }
}

fn main() {
    unsafe { go() }
}
