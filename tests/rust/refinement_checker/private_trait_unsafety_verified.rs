// A private trait's fns may be declared unsafe in the verified crate, as private fns may.
trait Strategy {
    unsafe fn early() -> bool;
    unsafe fn pick(&self, x: u8) -> u8;
}

struct Fwd;

impl Strategy for Fwd {
    unsafe fn early() -> bool { true }
    unsafe fn pick(&self, x: u8) -> u8 { x }
}

fn run<S: Strategy>(s: &S, x: u8) -> u8 {
    if unsafe { S::early() } { unsafe { s.pick(x) } } else { 0 }
}

pub fn go(x: u8) -> u8 { run(&Fwd, x) }
