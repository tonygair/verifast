// G75: no rewrite if two impls could apply. The generic impl below is for `P<C>` with `C: Copy`; since Local is not Copy,
// rustc accepts the second impl next to it. In `get`, `P<C>: Pat` is only assumed, so C can be Local: then
// `<P<C> as Pat>::S` is Other, not Inner. Taking it to be Inner (which has the field `n`) would be unsound.

pub trait Pat {
    type S;
}

pub struct Inner {
    n: u8,
}

pub struct Other {
    m: u8,
}

pub struct Local(u8);
pub struct P<C>(C);

impl<C: Copy> Pat for P<C> {
    type S = Inner;
}

impl Pat for P<Local> {
    type S = Other;
}

unsafe fn get<C>(s: *mut <P<C> as Pat>::S) where P<C>: Pat
//@ req *s |-> ?v;
//@ ens *s |-> v &*& v.n == v.n; //~should_fail
{
}

fn main() {}
