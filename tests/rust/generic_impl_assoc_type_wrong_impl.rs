// G75: `<Q<X> as Pat>::S<'a>` is Other<'a, X>, from Q's generic impl, not Inner<'a, X>, from P's. It has no field `n`.

pub trait Pat {
    type S<'a>;
}

pub struct Inner<'a, C> {
    n: u8,
    h: &'a u8,
    c: C,
}

pub struct Other<'a, C> {
    m: u8,
    h: &'a u8,
    c: C,
}

pub struct P<C>(C);
pub struct Q<C>(C);

impl<C> Pat for P<C> {
    type S<'a> = Inner<'a, C>;
}

impl<C> Pat for Q<C> {
    type S<'a> = Other<'a, C>;
}

pub struct Wrapper<'a, C>(<Q<C> as Pat>::S<'a>);

unsafe fn get_m<'a, C>(w: *mut Wrapper<'a, C>) -> u8
//@ req (*w).0 |-> ?i;
//@ ens (*w).0 |-> i &*& result == i.m;
{
    (*w).0.m
}

unsafe fn get_n<'a, C>(w: *mut Wrapper<'a, C>) -> u8
//@ req (*w).0 |-> ?i;
//@ ens (*w).0 |-> i &*& result == i.n; //~should_fail
{
    (*w).0.m
}

fn main() {}
