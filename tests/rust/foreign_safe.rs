// SOUNDNESS (G241): nobody verifies that this fn is safe, and it is not.

unsafe extern "C" {
    pub safe fn free(p: *mut u8); //~should_fail
}

fn main() {}
