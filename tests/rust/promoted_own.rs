// `&S { n: 0 }` is a constant, which VeriFast does not verify, but it takes the reference to be owned. So a struct with explicit type predicates
// can't be made there, also if it is not Copy (G280).
#![allow(dead_code)]

pub struct S { n: u32 }

//@ pred <S>.own(t, v) = v.n == 1;

fn variable() -> u32 {
    let s = S { n: 0 };
    let r = &raw const s;
    unsafe { (*r).n }
}

fn constant() {
    let r: &'static S = &S { n: 0 }; //~should_fail
    //@ leak <&'static S>.own(_, _);
}

fn main() {}
