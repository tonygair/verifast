// SOUNDNESS (G241): VeriFast does not verify a closure in the initializer of a static or constant.

pub static F: fn() = || unsafe { *(8 as *mut u8) = 1; }; //~should_fail

fn main() {}
