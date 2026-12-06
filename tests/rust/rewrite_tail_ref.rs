// SOUNDNESS (G234): the ghost command after `&mut x` is tagged as `&mut x.VeriFast_ghost_tail_0()`, a reference to a copy of x.

unsafe fn go()
//@ req true;
//@ ens true;
{
    let mut x: i32 = 1;
    let r: *mut i32 = &mut x /*@ assert true; @*/; //~should_fail
    *r = 2;
    if x == 2 {
        *(8 as *mut u8) = 1;
    }
}

fn main() {
    unsafe { go() }
}
