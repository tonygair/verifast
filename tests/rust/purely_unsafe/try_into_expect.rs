// `usize::try_into::<u8>()` with `Result::expect`, as in core::str::pattern's
// `<char as Pattern>::into_searcher` (`.len().try_into().expect("...")`).

use std::convert::TryInto;

unsafe fn narrow(n: usize) -> u8
//@ req thread_token(?t) &*& n <= 255;
//@ ens thread_token(t) &*& result == n;
{
    n.try_into().expect("fits in a u8")
}

// The value is kept, not reset.
unsafe fn narrow_wrong(n: usize) -> u8
//@ req thread_token(?t) &*& n <= 255;
//@ ens thread_token(t) &*& result == 0; //~should_fail
{
    n.try_into().expect("fits in a u8")
}

// Out of range, `try_into` gives an error, and `expect` panics: nothing is returned.
unsafe fn too_big(n: usize) -> u8
//@ req thread_token(?t) &*& t == currentThread &*& 256 <= n;
//@ ens false;
{
    n.try_into().expect("does not fit")
}

fn main() {}
