// verifast_options{ignore_unwind_paths}

// Enums with lifetime parameters (G120), and places that hold an enum, a `&[T]` or a `&str` (G121).

pub enum Part<'a> { Zero(usize), Copy(&'a [u8]) }

pub fn id<'a>(p: Part<'a>) -> Part<'a> { p }

pub fn ignore_enum<'a, 'b>(_p: &'b Part<'a>) {}

pub fn ignore_slice<'a, 'b>(_p: &'b &'a [u8]) {}

pub fn ignore_str<'a, 'b>(_p: &'b &'a str) {}

unsafe fn wrong<'a>(p: Part<'a>) -> Part<'a>
//@ req thread_token(?t) &*& <Part<'a>>.own(t, p);
//@ ens thread_token(t) &*& <Part<'static>>.own(t, result); //~should_fail
{
    p
}

fn main() {}
