// As extern_spec_lookalike.rs, for a type: its associated fns have such paths too.

#![allow(non_camel_case_types)]

enum foo {} //~should_fail

impl foo {
    pub unsafe fn one() -> u8 { 2 }
}

unsafe fn go() -> u8
//@ req true;
//@ ens result == 1;
{
    foo::one()
}

fn main() {
    unsafe { go(); }
}
