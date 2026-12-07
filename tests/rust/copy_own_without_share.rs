// S is Copy, but the memory that it owns is not: safe code could free it twice (G274).
#![allow(dead_code)]

pub struct S { p: *mut u8 } //~should_fail

impl Copy for S {}
impl Clone for S {
    fn clone(&self) -> S {
        loop {
            //@ inv true;
        }
    }
}

//@ pred <S>.own(t, s) = *s.p |-> ?_ &*& std::alloc::alloc_block(s.p, std::alloc::Layout::new::<u8>());

fn main() {}
