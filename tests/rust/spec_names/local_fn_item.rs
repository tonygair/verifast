// SOUNDNESS (G248): where a fn item was turned into a pointer, a local variable with the same name was taken for it.
unsafe fn g()
//@ req true;
//@ ens true;
{}

unsafe fn h()
//@ req true;
//@ ens true;
{}

unsafe fn wrong()
//@ req true;
//@ ens true;
{
    let g: unsafe fn() = h;
    let q: unsafe fn() = h;
    let r: unsafe fn() = self::g;
    //@ assert g == q;
    //@ assert r == q; //~should_fail
}

unsafe fn right()
//@ req true;
//@ ens true;
{
    let p: unsafe fn() = g;
    let g: unsafe fn() = h;
    let r: unsafe fn() = self::g;
    //@ assert r == p;
}

fn main() {}
