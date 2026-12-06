// As closure-in-specced-fn_verified.rs, but the closure body differs: must be rejected.

pub fn byteset(bytes: &[u8]) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    bytes.iter().fold(0, |a, &b| (b as u64) & a)
}

fn main() {}
