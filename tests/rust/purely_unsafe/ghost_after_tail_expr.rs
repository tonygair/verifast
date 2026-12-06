// A ghost command after the tail expression of a block runs after the tail expression is
// evaluated, and the block keeps its value.

/*@

pred p() = true;
pred q() = true;

lem p_to_q()
    req p();
    ens q();
{
    open p();
    close q();
}

@*/

unsafe fn g() -> u8
//@ req p();
//@ ens p() &*& result == 7;
{
    7
}

// After a call in tail position.
unsafe fn tail_call() -> u8
//@ req p();
//@ ens q() &*& result == 7;
{
    g()
    //@ p_to_q();
}

// After an `unsafe { if .. { .. } else { .. } }` tail, inside a match arm.
unsafe fn tail_in_arm(c: bool, d: Option<u8>) -> u8
//@ req p();
//@ ens q() &*& result == 7;
{
    match d {
        None => {
            unsafe { if c { g() } else { g() } }
            //@ p_to_q();
        }
        Some(_) => {
            let r = g();
            //@ p_to_q();
            r
        }
    }
}

// After an arm expression, before the comma; and two ghost commands in a row (a block comment).
unsafe fn tail_arm_comma(c: bool) -> u8
//@ req p();
//@ ens q() &*& result == 7;
{
    match c {
        true => g() //@ p_to_q();
        ,
        false => g()
            //@ open p();
            /*@ close p(); @*/
            //@ p_to_q();
    }
}

// The ghost command runs after the tail call: before it, q() is not available.
unsafe fn ghost_runs_after_call() -> u8
//@ req p();
//@ ens q() &*& result == 7;
{
    g()
    //@ open q(); //~should_fail
}

// The block's value is the tail expression's value.
unsafe fn value_kept() -> u8
//@ req p();
//@ ens q() &*& result == 8; //~should_fail
{
    g()
    //@ p_to_q();
}

// A const fn cannot call the tag method; its ghost commands keep the statement tag, which is right
// after a unit-typed statement such as this `if`.
const fn in_const_fn(c: bool)
//@ req true;
//@ ens true;
{
    if c {
    }
    //@ assert true;
}

fn main() {
    unsafe {
        //@ close p();
        tail_call();
        //@ open q();
    }
}
