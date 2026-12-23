// As root_prelude_fn.rs, in a module. VeriFast looks a path `core::x` that it does not find up as `std::x`, so a call of a
// specless fn `core::mem::size_of` of a module `core` would get std::mem::size_of's contract. The MIR exporter refuses the module.
#![allow(dead_code)]

mod core { //~should_fail
    pub mod mem {
        pub fn size_of<T>() -> usize {
            12345
        }
    }
}

fn f() -> usize
//@ req true;
//@ ens result == 1;
{
    crate::core::mem::size_of::<u8>()
}

fn main() {}
