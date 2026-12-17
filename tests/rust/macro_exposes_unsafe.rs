// SOUNDNESS (G348): in another crate, even one with #![forbid(unsafe_code)], `read!(false)` is accepted, and nobody verifies the unsafe block.
pub unsafe fn read(b: bool) -> u8
//@ req b;
//@ ens true;
{
    if b {
        1
    } else {
        //@ assert false;
        unsafe { *(8 as *const u8) }
    }
}

#[macro_export]
macro_rules! read { ($b:expr) => { unsafe { $crate::read($b) } } } //~should_fail

fn main() {}
