// -trust_fn path: a skipped fn can be called by its generated contract only if the user names it, and it is shown as NOT VERIFIED.
// See testsuite.mysh for what is named in each run.

pub struct Private { x: u8 }

pub struct Public { pub x: u8 }

fn one() -> u8 { 1 }

fn other() -> u8 { 2 }

fn make_private() -> Private { Private { x: 0 } }

fn make_nested() -> Option<(u8, Private)> { None }

unsafe fn not_safe() -> u8 { 3 }

fn with_spec() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ safety_proof { let result = call(); close u8_own(_t, result); }
{
    4
}

impl Clone for Public {
    fn clone(&self) -> Public { Public { x: self.x } }
}

pub unsafe fn call_one() -> u8
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
{
    one()
}

fn main() {}
