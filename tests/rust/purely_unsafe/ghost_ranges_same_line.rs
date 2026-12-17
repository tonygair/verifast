// Several ghost ranges on one line run in order, each once: as statements and after a tail expression.

/*@

pred p() = true;
pred q() = true;
pred r() = true;

lem p_to_q()
    req p();
    ens q();
{
    open p();
    close q();
}

lem q_to_r()
    req q();
    ens r();
{
    open q();
    close r();
}

@*/

unsafe fn g() -> u8
//@ req p();
//@ ens p() &*& result == 7;
{
    7
}

// Two ghost statements on one line: the second needs the first's result.
unsafe fn two_stmts()
//@ req p();
//@ ens r();
{
    let x = 1;
    /*@ p_to_q(); @*/ /*@ q_to_r(); @*/
}

// Two ghost commands after a tail expression, on one line.
unsafe fn two_after_tail() -> u8
//@ req p();
//@ ens r() &*& result == 7;
{
    g() /*@ p_to_q(); @*/ /*@ q_to_r(); @*/
}

// The second range's assert is checked (it is false here).
unsafe fn second_checked()
//@ req p();
//@ ens q();
{
    let x = 1;
    /*@ p_to_q(); @*/ /*@ assert false; @*/ //~should_fail
}

// Likewise after a tail expression.
unsafe fn second_checked_after_tail() -> u8
//@ req p();
//@ ens q() &*& result == 7;
{
    g() /*@ p_to_q(); @*/ /*@ assert false; @*/ //~should_fail
}

fn main() {}
