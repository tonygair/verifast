// The honest twins of rewrite_tail_temporary.rs and rewrite_tail_temporary_forms.rs.

struct WriteOnDrop { dst: *mut u8 }

/*@
pred <WriteOnDrop>.own(t, v) = *v.dst |-> _;
@*/

impl Drop for WriteOnDrop {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?v &*& <WriteOnDrop>.own(t, v);
    //@ ens thread_token(t) &*& (*self).dst |-> v.dst &*& struct_WriteOnDrop_padding(self) &*& *v.dst |-> 42;
    {
        //@ open <WriteOnDrop>.own(t, v);
        //@ open_points_to(self);
        unsafe { *self.dst = 42; }
    }
}

unsafe fn mk(p: *mut u8) -> WriteOnDrop
//@ req thread_token(?t) &*& *p |-> ?v;
//@ ens thread_token(t) &*& *p |-> v &*& result.dst == p;
{
    WriteOnDrop { dst: p }
}

// The ghost command after the `let`: the temporary value is still there at `*p`.
unsafe fn after_let(p: *mut u8) -> u8
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> _ &*& result == 0;
{
    *p = 0;
    let _x = (&mut mk(p), 0u8);
    let r = *p;
    //@ close <WriteOnDrop>.own(t, WriteOnDrop { dst: p });
    r
}

unsafe fn read(p: *const u8) -> u8
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == v;
{
    *p
}

unsafe fn five() -> u8
//@ req true;
//@ ens result == 5;
{
    5
}

// The arguments of a fn don't live longer than the statement, so a tag changes nothing.
unsafe fn argument() -> u8
//@ req true;
//@ ens result == 5;
{
    let r = read(&raw mut *&mut five()) /*@ assert true; @*/;
    r
}

// A part of a variable is no temporary value.
unsafe fn variable() -> u8
//@ req true;
//@ ens result == 7;
{
    let x = 7u8;
    let y = (&raw const x, 0u8) /*@ assert true; @*/;
    *y.0
}

// `*` of a raw pointer
unsafe fn raw_pointer(p: *mut u8) -> u8
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == v;
{
    let q = &raw mut *p /*@ assert true; @*/;
    *q
}

fn main() {}
