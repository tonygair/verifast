// Attacks A07 and A12 (fix round, Part A): `return f::<'k>(..);` as the statement of a statement-scoped `let_lft`. The return
// path never reaches the scope's end, so the call is outside the scope. Still refused, now with a message that says why
// ("No such lifetime: 'k. A lifetime declared with let_lft is in scope only on the paths ..."). (Run with a check of the
// reason.)

unsafe fn nop()
//@ req true;
//@ ens true;
{
}

unsafe fn id_lft<'a>(x: u8) -> u8
//@ req [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a) &*& result == x;
{
    x
}

unsafe fn f() -> u8
//@ req true;
//@ ens result == 5;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    return id_lft/*@::<'k>@*/(5);
}

fn main() {}
