// A struct can contain itself, through an associated type. rustc only complains if it needs the size, so not here. The search for the UnsafeCells in such a
// struct, and for the fields that need memory, has to end.
#![allow(dead_code)]
use std::cell::UnsafeCell;

trait Tr {
    type A;
}

impl Tr for u8 {
    type A = Knot;
}

struct Knot {
    x: <u8 as Tr>::A,
    y: (<u8 as Tr>::A, [<u8 as Tr>::A; 2]),
    v: UnsafeCell<u8>,
}

impl Tr for u16 {
    type A = KnotWithoutCell;
}

struct KnotWithoutCell {
    x: <u16 as Tr>::A,
    y: <u16 as Tr>::A,
}

fn main() {}
