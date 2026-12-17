// -trust_fn is refused for an impl fn whose trait fn has a contract: callers rely on that contract, which can say more than the generated
// one that the user trusts. Here it says that the result is 1, but the impls return 2. See testsuite.mysh for what is named in each run.

pub struct S { pub x: u8 }

pub enum E { A }

unsafe trait WithContract {
    fn f() -> u8
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& result == 1;
    {
        1
    }
}

unsafe impl WithContract for S {
    fn f() -> u8 { 2 }
}

unsafe impl WithContract for E {
    fn f() -> u8 { 2 }
}

// The control: no contract in the trait, so the generated one is all that a caller gets.
trait WithoutContract {
    fn g() -> u8;
}

impl WithoutContract for S {
    fn g() -> u8 { 2 }
}

unsafe fn call_g() -> u8
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
{
    <S as WithoutContract>::g()
}

fn main() {}
