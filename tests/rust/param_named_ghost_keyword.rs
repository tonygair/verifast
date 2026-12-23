// A parameter whose name is a keyword only in ghost code, such as `pred` in core::slice::Split::new(slice, pred). In ghost
// code, `pred` between backquotes is the identifier pred (the escape the lexer has for any word in a ghost range).

unsafe fn add_one(pred: u8) -> u8
//@ req `pred` < 10;
//@ ens result == `pred` + 1;
{
    pred + 1
}

// Must fail: the result is `pred` + 1.
unsafe fn add_one_wrong(pred: u8) -> u8
//@ req `pred` < 10;
//@ ens result == `pred` + 2; //~should_fail
{
    pred + 1
}

// As in Split::new: the contract speaks of the own of the parameter.
fn keep<P>(pred: P) -> P
//@ req thread_token(?t) &*& <P>.own(t, `pred`);
//@ ens thread_token(t) &*& <P>.own(t, result) &*& result == `pred`;
{
    pred
}

// Must fail: the result is the parameter `pred`.
fn keep_wrong<P>(pred: P) -> P
//@ req thread_token(?t) &*& <P>.own(t, `pred`);
//@ ens thread_token(t) &*& <P>.own(t, result) &*& result != `pred`; //~should_fail
{
    pred
}

fn main() {
    unsafe {
        let x = add_one(3);
        //@ assert x == 4;
    }
}
