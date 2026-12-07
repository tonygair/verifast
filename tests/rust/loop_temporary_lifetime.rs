// verifast_options{ignore_unwind_paths}

// The type of a temporary has a lifetime that is only known once the body of the loop has been checked (G215). The branch that leaves
// the loop is verified after that.

use std::marker::PhantomData;
use std::ptr::NonNull;

pub struct Mu<'a>(PhantomData<&'a mut ()>);
pub struct C<X> { h: usize, p: NonNull<u8>, m: PhantomData<X> }

unsafe fn copy_of<'a, 'b>(c: &'b mut C<Mu<'a>>) -> C<Mu<'b>>
//@ req *c |-> ?v;
//@ ens *c |-> v &*& result.h == v.h;
{
    //@ open_points_to(c);
    C { h: c.h, p: c.p, m: PhantomData }
    //@ close_points_to(c);
}

unsafe fn consume<'a>(_c: C<Mu<'a>>)
//@ req true;
//@ ens true;
{
}

unsafe fn repeat<'a>(c: &mut C<Mu<'a>>, r: std::ops::Range<usize>)
//@ req *c |-> ?v;
//@ ens *c |-> v;
{
    for i in r {
        /*@
        req iter |-> ?it &*& *c |-> v;
        ens iter |-> ?it1 &*& *c |-> v;
        @*/
        consume(copy_of(c));
    }
}

unsafe fn repeat_consistent<'a>(c: &mut C<Mu<'a>>, r: std::ops::Range<usize>)
//@ req *c |-> ?v;
//@ ens *c |-> v &*& false; //~should_fail
{
    for i in r {
        /*@
        req iter |-> ?it &*& *c |-> v;
        ens iter |-> ?it1 &*& *c |-> v;
        @*/
        consume(copy_of(c));
    }
}

fn main() {}
