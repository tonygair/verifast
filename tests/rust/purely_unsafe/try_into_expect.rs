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

// The message needs a read permission and must be valid UTF-8, because the panic reads it (G338). The permission comes back.
unsafe fn with_message(n: usize, msg: &str) -> u8
//@ req thread_token(?t) &*& n <= 255 &*& [?g](msg as *u8)[..msg.len()] |-> ?cs &*& is_valid_utf8(cs) == true;
//@ ens thread_token(t) &*& result == n &*& [g](msg as *u8)[..msg.len()] |-> cs;
{
    n.try_into().expect(msg)
}

// Without the permission, as for a message whose memory was freed.
unsafe fn message_freed(n: usize, msg: &str) -> u8
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
{
    n.try_into().expect(msg) //~should_fail
}

unsafe fn message_too_short(n: usize, msg: &str) -> u8
//@ req thread_token(?t) &*& t == currentThread &*& [?g](msg as *u8)[..msg.len() - 1] |-> ?cs &*& 1 < msg.len() &*& is_valid_utf8(cs) == true;
//@ ens thread_token(t) &*& [g](msg as *u8)[..msg.len() - 1] |-> cs;
{
    n.try_into().expect(msg) //~should_fail
}

unsafe fn message_not_utf8(n: usize, msg: &str) -> u8
//@ req thread_token(?t) &*& t == currentThread &*& [?g](msg as *u8)[..msg.len()] |-> ?cs;
//@ ens thread_token(t) &*& [g](msg as *u8)[..msg.len()] |-> cs;
{
    n.try_into().expect(msg) //~should_fail
}

fn main() {}
