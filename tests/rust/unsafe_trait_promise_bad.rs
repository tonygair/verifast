// What G152 does not allow. (unsafe_trait_promise.rs: what it does.)

pub struct S { x: u8 }
pub enum E {}
pub type AliasS = S;

// 1. The same promise on a SAFE trait: a safe impl, possibly in another crate, need not keep it.
pub trait SafeTrait {
    fn small() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10; //~should_fail
}

// 2. An unsafe supertrait does not make a trait unsafe: `impl Sub for X` is safe code.
pub unsafe trait Super {}
pub trait Sub: Super {
    fn small() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10; //~should_fail
}

// 3. Nor does an unsafe subtrait make its supertrait unsafe.
pub trait Base {
    fn small() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10; //~should_fail
}
pub unsafe trait UnsafeSub: Base {}

// 4. An unsafe trait's contract still may not ask for more than safe callers have...
pub unsafe trait AsksMore {
    fn f(x: usize) -> usize; //~should_fail
    //@ req thread_token(currentThread) &*& x < 10;
    //@ ens thread_token(currentThread);
}

// 5. ... nor withhold what the fn's type requires, here the thread token ...
pub unsafe trait GivesLess {
    fn f() -> usize; //~should_fail
    //@ req true;
    //@ ens true;
}

// 6. ... nor give back less than the fn's type does.
pub unsafe trait ReturnsLess {
    fn f() -> usize; //~should_fail
    //@ req thread_token(currentThread);
    //@ ens true;
}

// 7. Impls that do not keep the promise: a struct, an enum, through an alias, for a reference, a blanket impl, in a module.
pub unsafe trait P1 {
    fn small() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10; //~should_fail
}
unsafe impl P1 for S {
    fn small() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result == 10;
    { 10 }
}

pub unsafe trait P2 {
    fn small() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10; //~should_fail
}
unsafe impl P2 for E {
    fn small() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result == 10;
    { 10 }
}

pub unsafe trait P3 {
    fn small() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10; //~should_fail
}
unsafe impl P3 for AliasS {
    fn small() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result == 10;
    { 10 }
}

pub unsafe trait P4 {
    fn small() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10; //~should_fail
}
unsafe impl<'a, T> P4 for &'a mut T {
    fn small() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result == 10;
    { 10 }
}

pub unsafe trait P5 {
    fn small() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10; //~should_fail
}
unsafe impl<T> P5 for T {
    fn small() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result == 10;
    { 10 }
}

pub mod m {
    pub struct M { x: u8 }
    pub unsafe trait P6 {
        fn small() -> usize;
        //@ req thread_token(currentThread);
        //@ ens thread_token(currentThread) &*& result < 10; //~should_fail
    }
    unsafe impl P6 for M {
        fn small() -> usize
        //@ req thread_token(currentThread);
        //@ ens thread_token(currentThread) &*& result == 10;
        { 10 }
    }
}

// 8. An impl whose own postcondition is weaker than the promise, although its body keeps it.
pub unsafe trait P7 {
    fn small() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10; //~should_fail
}
unsafe impl P7 for S {
    fn small() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread);
    { 3 }
}

// 9. A default method relies on the required fn's promise; an override of the default breaks what the default promises.
pub unsafe trait P8 {
    fn small() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10;

    fn also_small() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10; //~should_fail
    { Self::small() }
}
unsafe impl P8 for S {
    fn small() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result == 3;
    { 3 }

    fn also_small() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result == 10;
    { 10 }
}

// 10. An impl without an explicit spec is checked through its generated contract, so it does not keep a promise.
pub unsafe trait P9 {
    fn small() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10; //~should_fail
}
unsafe impl P9 for S {
    fn small() -> usize { 3 }
}

fn main() {}
