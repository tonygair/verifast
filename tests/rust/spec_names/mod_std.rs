// SOUNDNESS. The fn in the crate's own module `std` was taken for the one in the real std (or core).
#![no_std]
#![crate_type = "lib"]
pub mod std { pub mod hint { //~should_fail
    pub unsafe fn unreachable_unchecked() -> !
    //@ req true;
    //@ ens false;
    { loop {
        //@ inv true;
    } }
} }
pub fn bad() { unsafe { core::hint::unreachable_unchecked() } }
