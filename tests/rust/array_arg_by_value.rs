// An array passed by value: the callee gets the array value that the caller's memory holds, not its address.

unsafe fn expect_5_7(_x: [usize; 2])
//@ req Array_elems(_x) == cons(5, cons(7, nil));
//@ ens true;
{}

unsafe fn named(a: usize)
//@ req a == 5;
//@ ens true;
{
    let arr = [a, 7];
    expect_5_7(arr);
}

unsafe fn temporary(a: usize)
//@ req a == 5;
//@ ens true;
{
    expect_5_7([a, 7]);
}

unsafe fn after_write()
//@ req true;
//@ ens true;
{
    let mut arr = [5, 8];
    arr[1] = 7;
    expect_5_7(arr);
}

unsafe fn wrong_value()
//@ req true;
//@ ens true;
{
    expect_5_7([5, 8]); //~should_fail
}

unsafe fn old_value()
//@ req true;
//@ ens true;
{
    let mut arr = [5, 7];
    arr[1] = 8;
    expect_5_7(arr); //~should_fail
}

fn main() {}
