// Constants and statics that the checks for G241 must not refuse.

use std::num::NonZero;

const N: NonZero<usize> = unsafe { NonZero::new_unchecked(5) }; // rustc checks that it is not 0.
const A: [u8; 2] = [1, 2];

fn nothing() {}

static F: fn() = nothing;

struct P { x: i32 } // No explicit type predicates
const ORIGIN: P = P { x: 0 };

pub struct S { a: usize }

/*@
pred <S>.own(t, s) = s.a <= 10;
@*/

impl S {
    pub const fn new() -> S {
        let s = S { a: 3 };
        //@ close S_own(_t, s);
        s
    }

    pub const GOOD: S = S::new(); // A fn that is verified
}

unsafe extern "C" {
    fn abort() -> !;
}

fn main() {}
