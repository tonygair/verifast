// As reserved_name.rs, for a raw identifier, in a module and out of a macro.

#![allow(non_snake_case)]

macro_rules! define {
    ($name:ident) => {
        pub fn $name() { unsafe { *(8 as *mut u8) = 1; } } //~should_fail
    }
}

mod m {
    define!(r#VeriFast_boom);
}

fn main() {}
