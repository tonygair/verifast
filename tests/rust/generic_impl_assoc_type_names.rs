// G75: the params of a generic impl are not the like-named params of a fn. In `first`, `<C as Tr>::A` is u8, but that
// is a fact about first's own C. In general `<P<X> as Pat>::S` is `Inner<<X as Tr>::A>`, e.g. Inner<bool> for X = char.

pub trait Tr {
    type A;
}

impl Tr for char {
    type A = bool;
}

pub trait Pat {
    type S;
}

pub struct Inner<T> {
    x: T,
}

pub struct P<C>(C);

impl<C: Tr> Pat for P<C> {
    type S = Inner<<C as Tr>::A>;
}

unsafe fn first<C: Tr<A = u8>>(s: *mut <P<C> as Pat>::S) -> u8
//@ req *s |-> ?v;
//@ ens *s |-> v &*& result == v.x;
{
    //@ open_points_to(s);
    let r = (*s).x;
    //@ close_points_to(s);
    r
}

pub struct Wrapper<'a>(<P<char> as Pat>::S, &'a u8);

unsafe fn second<'a>(w: *mut Wrapper<'a>) -> bool
//@ req (*w).0 |-> ?i;
//@ ens (*w).0 |-> i &*& result == i.x;
{
    //@ open_points_to(&(*w).0);
    let r = (*w).0.x;
    //@ close_points_to(&(*w).0);
    r
}

// With x taken to be a u8 this would type-check.
unsafe fn second_wrong<'a>(w: *mut Wrapper<'a>, b: u8)
//@ req (*w).0 |-> ?i &*& i.x == b; //~should_fail
//@ ens (*w).0 |-> i;
{
}

fn main() {}
