// A private trait that a public trait names as its supertrait and a public fn returns as a trait object.
// Other crates still cannot call its fns: they are private items (E0624), so they may become unsafe.
trait Strategy {
    unsafe fn pick(&self, x: u8) -> u8;
}

pub struct Fwd;

impl Strategy for Fwd {
    unsafe fn pick(&self, x: u8) -> u8 { x }
}

pub trait Public: Strategy {}

impl Public for Fwd {}

pub fn get() -> Box<dyn Strategy> { Box::new(Fwd) }

pub fn go(x: u8) -> u8 { unsafe { get().pick(x) } }
