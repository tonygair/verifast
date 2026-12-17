// SOUNDNESS (G348): see macro_exposes_unsafe.rs. The unsafe block is what a private macro gets as an argument, and it makes the exported one.
macro_rules! make {
    ($e:expr) => {
        #[macro_export]
        macro_rules! m { () => { $e } } //~should_fail
    }
}

make!(unsafe { *(8 as *const u8) });

fn main() {}
