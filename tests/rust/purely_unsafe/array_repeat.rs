// Array repeat expressions `[x; N]` with a literal length N: each element is assigned `x`.

unsafe fn repeat_elems() -> u8
//@ req true;
//@ ens result == 7;
{
    let a = [7u8; 3];
    let p = &raw const a as *const u8;
    let x = *p;
    //@ assert [_](*(p + 2)) |-> ?z &*& z == 7;
    x
}

unsafe fn repeat_zero_len() -> u8
//@ req true;
//@ ens true;
{
    let a = [7u8; 0];
    0
}

// Every element is the repeated value.
unsafe fn repeat_wrong() -> u8
//@ req true;
//@ ens result == 0; //~should_fail
{
    let a = [7u8; 3];
    *(&raw const a as *const u8)
}

fn main() {}
