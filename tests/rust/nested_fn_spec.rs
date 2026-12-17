// A contract on a fn inside a fn is that fn's, not a ghost command of the outer one (G174)

unsafe fn outer(x: u8) -> u8
//@ req x < 10;
//@ ens result == x + 2;
{
    unsafe fn inner(y: u8) -> u8
    //@ req y < 20;
    //@ ens result == y + 1;
    {
        //@ assert y < 20;
        y + 1
    }
    let r = inner(x);
    //@ assert r == x + 1;
    inner(r)
}

unsafe fn outer_bad(x: u8) -> u8
//@ req x < 10;
//@ ens true;
{
    unsafe fn inner(y: u8) -> u8
    //@ req y < 5;
    //@ ens true;
    {
        y
    }
    inner(x) //~should_fail
}

fn main() {}
