// A private trait's fns may be declared unsafe in the verified crate, as private fns may.
trait Strategy {
    fn early() -> bool;
    fn pick(&self, x: u8) -> u8;
}

struct Fwd;

impl Strategy for Fwd {
    fn early() -> bool { true }
    fn pick(&self, x: u8) -> u8 { x }
}

fn run<S: Strategy>(s: &S, x: u8) -> u8 {
    if S::early() { s.pick(x) } else { 0 }
}

pub fn go(x: u8) -> u8 { run(&Fwd, x) }
