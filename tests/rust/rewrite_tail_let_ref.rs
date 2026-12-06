// SOUNDNESS (G234): as rewrite_tail_ref.rs, for a `ref` pattern.

unsafe fn go()
//@ req true;
//@ ens true;
{
    let mut x: i32 = 1;
    let ref mut r = x /*@ assert true; @*/; //~should_fail
    *r = 2;
    if x == 2 {
        *(8 as *mut u8) = 1;
    }
}

fn main() {
    unsafe { go() }
}
