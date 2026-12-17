// Ghost code can name a field whose name is a keyword only in ghost code (G291), such as `pred` in core::slice::Split.

pub struct S { pred: u8, open: u16, v: u32 }

pub struct Outer { handle: S }

unsafe fn get(s: *const S) -> u8
//@ req (*s).pred |-> ?v;
//@ ens (*s).pred |-> v &*& result == v;
{
    (*s).pred
}

unsafe fn get_nested(o: *const Outer) -> u16
//@ req (*o).handle.open |-> ?v;
//@ ens (*o).handle.open |-> v &*& result == v;
{
    (*o).handle.open
}

unsafe fn read(s: *const S) -> u8
//@ req *s |-> ?s0;
//@ ens *s |-> s0 &*& result == s0.pred;
{
    (*s).pred
}

unsafe fn new(p: u8) -> S
//@ req true;
//@ ens result == S { pred: p, open: 2, v: 3 };
{
    S { pred: p, open: 2, v: 3 }
}

unsafe fn new_wrong(p: u8) -> S
//@ req true;
//@ ens result == S { pred: 2, open: 2, v: 3 }; //~should_fail
{
    S { pred: p, open: 2, v: 3 }
}

unsafe fn other_field(s: *const S) -> u16
//@ req *s |-> ?s0;
//@ ens *s |-> s0 &*& result == s0.pred; //~should_fail
{
    (*s).open
}

fn main() {}
