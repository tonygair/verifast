// SOUNDNESS (G241): VeriFast does not verify the initializer of a static or constant. This one makes a safe fn pointer out of a fn
// that cannot be called.

unsafe fn evil()
//@ req false;
//@ ens true;
{
    *(8 as *mut u8) = 1;
}

pub static F: fn() = unsafe { std::mem::transmute(evil as unsafe fn()) }; //~should_fail

fn main() {}
