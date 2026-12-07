// Constants and statics that the checks for G241 must not refuse.

use std::num::NonZero;

const N: NonZero<usize> = unsafe { NonZero::new_unchecked(5) }; // rustc checks that it is not 0.
const A: [u8; 2] = [1, 2];

fn nothing() {}

static F: fn() = nothing;

struct P { pub x: i32 } // No explicit type predicates, and a public field: its own is that of its fields.
const ORIGIN: P = P { x: 0 };

pub struct Marker; // Other crates can make it too, so its own is true.
pub const MARKER: Marker = Marker;

enum E { A(u8), B }
static E1: [E; 2] = [E::A(1), E::B];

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
    pub const A: usize = S::new().a; // Only reads a number
    pub const A_BY_PATTERN: usize = { let S { a } = S::new(); a };
    pub const A_BY_REF: bool = { let s = S::new(); let r = &s.a; *r == 3 };
}

unsafe extern "C" {
    fn abort() -> !;
}

fn main() {}
