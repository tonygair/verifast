// A `pub(crate)` trait is restricted: its fns are private to the crate, so they may become unsafe.
mod m {
    pub(crate) trait Hidden {
        fn h() -> u8;
    }
}
