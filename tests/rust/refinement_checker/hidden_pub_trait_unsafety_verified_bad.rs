// A `pub` trait in a private module: other crates cannot name it, but its fns are public items, so they
// could be called through a bound or a trait object if the trait leaked. Its fns must keep their safety.
mod m {
    pub trait Hidden {
        unsafe fn h() -> u8;
    }
}
