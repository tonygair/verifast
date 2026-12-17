// The same for a variant, in a module
pub mod m {
    pub use foo::{E, E::*};

    fn B__VeriFast_wrapper() {}
}

pub fn f() -> u32 { 2 }

fn main() {}
