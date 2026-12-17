#[unsafe(no_mangle)]
extern "C" fn g(x: u8) -> u8 { x ^ 1 }

// It has the same attributes as g, but it is a second symbol. Other code can call it, or have a symbol with that name too.
extern "C" fn g__VeriFast_specialized(x: u8) -> u8 { #![unsafe(no_mangle)] x ^ 1 }

pub fn f(x: u8) -> u8 { g(x) }

fn main() {}
