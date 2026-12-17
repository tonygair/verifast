// A lifetime argument of a call that MIR erases and that the argument types do not determine (here the lifetime
// of the reborrow `&mut *s` passed as `self`) is instantiated with a lifetime of the caller whose token the caller
// holds, instead of 'static. The caller must still supply the callee's whole precondition.

pub struct S { x: usize }

impl S {
    pub fn bump(&mut self) -> usize {
        0
    }
}

// The generated contract of `caller` gives it a token for the lifetime of `s`.
pub fn caller(s: &mut S) -> usize {
    s.bump()
}

unsafe fn caller_with_token<'b>(s: *mut S) -> usize
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('b) &*& *s |-> ?v &*& <S>.own(t, v);
//@ ens thread_token(t) &*& [q]lifetime_token('b) &*& *s |-> ?v1 &*& <S>.own(t, v1);
{
    (*s).bump()
}

// Without any lifetime token, the callee's precondition cannot be met.
unsafe fn caller_without_token(s: *mut S) -> usize
//@ req thread_token(?t) &*& t == currentThread &*& *s |-> ?v &*& <S>.own(t, v);
//@ ens thread_token(t) &*& *s |-> ?v1 &*& <S>.own(t, v1);
{
    (*s).bump() //~should_fail
}

fn main() {}
