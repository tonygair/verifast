// The ownership of a pair is the ownership of its components (prelude's open/close_tuple_2_own, as for tuples
// of four).

unsafe fn close_pair(v: (u8, bool))
//@ req <u8>.own(?t, v.0) &*& <bool>.own(t, v.1);
//@ ens <(u8, bool)>.own(t, v);
{
    //@ close_tuple_2_own(t, v);
}

unsafe fn open_pair(v: &(u16, usize))
//@ req [?f](*v) |-> ?p &*& <(u16, usize)>.own(?t, p);
//@ ens [f](*v) |-> p &*& <u16>.own(t, p.0) &*& <usize>.own(t, p.1);
{
    //@ open_tuple_2_own(t, p);
}

// Closing needs the ownership of every component.
unsafe fn close_pair_missing<T>(v: &(T, usize))
//@ req [?f](*v) |-> ?p &*& <usize>.own(?t, p.1);
//@ ens [f](*v) |-> p &*& <(T, usize)>.own(t, p);
{
    //@ close_tuple_2_own(t, p); //~should_fail
}

fn main() {}
