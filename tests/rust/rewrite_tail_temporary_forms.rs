// SOUNDNESS (G417): as rewrite_tail_temporary.rs, for the other forms of expressions in which a temporary value can live longer. Each `--cfg` adds one
// statement that has to be refused. With references rather than raw pointers, rustc refuses some of them, because of the tag.
#![allow(unexpected_cfgs, unused_parens, unused_variables)]

struct D { x: u8 }

unsafe fn mk() -> D
//@ req true;
//@ ens true;
{
    D { x: 0 }
}

unsafe fn go(c: bool)
//@ req true;
//@ ens true;
{
    #[cfg(block)]
    let _x = {
        (&raw const *&mk(), 0u8)
        //@ assert true;
    };
    #[cfg(arm)]
    let _x = match c {
        true => (&raw const *&mk(), 0u8) /*@ assert true; @*/,
        false => (&raw const *&mk(), 1u8),
    };
    #[cfg(a_match)]
    let _x = (match c { true => &raw const *&mk(), false => &raw const *&mk() }) /*@ assert true; @*/;
    #[cfg(an_if)]
    let _x = (if c { &raw const *&mk() } else { &raw const *&mk() }) /*@ assert true; @*/;
    #[cfg(a_struct)]
    let _x = std::ops::RangeFrom { start: &raw const *&mk() } /*@ assert true; @*/;
    #[cfg(a_constructor)]
    let _x = Some(&raw const *&mk()) /*@ assert true; @*/;
    #[cfg(an_array)]
    let _x = [&raw const *&mk()] /*@ assert true; @*/;
    #[cfg(a_cast)]
    let _x = (&raw const *&mk() as *const u8) /*@ assert true; @*/;
    #[cfg(parentheses)]
    let _x = (&raw const *&mk()) /*@ assert true; @*/;
    #[cfg(a_field)]
    let _x = (&raw const (*&mk()).x) /*@ assert true; @*/;
    #[cfg(an_inner_block)]
    let _x = ({ &raw const *&mk() }) /*@ assert true; @*/;
}

fn main() {}
