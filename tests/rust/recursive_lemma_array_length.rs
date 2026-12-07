// G379: a lemma can call itself if it keeps full permission for a field that has bytes. In ghost code, the length of an array type can be negative. Such a field does
// not count, though its size is not 0.
#![allow(dead_code)]

pub struct G<X> { v: X }
pub struct Bytes<const N: usize> { v: [u8; N] }
pub struct Items<X, const N: usize> { v: [X; N] }

/*@

lem make<X>(p: *G<X>)
    req p as usize != 0 &*& pointer_within_limits(p) == true &*& p as usize % std::mem::align_of::<G<X>>() == 0 &*& std::mem::size_of::<G<X>>() == 0;
    ens (*p).v |-> _;
{
    close array_::<u8>(p as *u8, 0, nil);
    from_u8s_::<G<X>>(p);
    open_points_to_(p);
}

lem negative<K>(p: *G<[u8; K]>)
    req p as usize != 0 &*& pointer_within_limits(p) == true &*& p as usize % std::mem::align_of::<G<[u8; K]>>() == 0 &*& std::mem::size_of::<G<[u8; K]>>() == 0 &*&
        int_of_const(typeid(K)) < 0;
    ens false;
{
    make::<[u8; K]>(p);
    negative::<K>(p); //~should_fail
}

// The size of the field is 1.
lem two_negatives<K, M>(p: *G<[[u8; K]; M]>)
    req p as usize != 0 &*& pointer_within_limits(p) == true &*& p as usize % std::mem::align_of::<G<[[u8; K]; M]>>() == 0 &*&
        std::mem::size_of::<G<[[u8; K]; M]>>() == 0 &*& int_of_const(typeid(K)) == -1 &*& int_of_const(typeid(M)) == -1;
    ens false;
{
    make::<[[u8; K]; M]>(p);
    two_negatives::<K, M>(p); //~should_fail
}

// Honest lemmas. Each call keeps an array that has bytes.

pred all_bytes<N>(p: *Bytes<N>, count: i32) = if count <= 0 { true } else { (*p).v |-> ?v &*& all_bytes(p + 1, count - 1) };

lem all_bytes_ok<N>(b: bool, p: *Bytes<N>, count: i32)
    req if b { true } else { true } &*& all_bytes::<N>(p, count) &*& 0 < int_of_const(typeid(N));
    ens all_bytes::<N>(p, count);
{
    open all_bytes::<N>(p, count);
    if count > 0 { all_bytes_ok::<N>(b, p + 1, count - 1); }
    close all_bytes::<N>(p, count);
}

pred all_items<X, N>(p: *Items<X, N>, count: i32) = if count <= 0 { true } else { (*p).v |-> ?v &*& all_items(p + 1, count - 1) };

lem all_items_ok<X, N>(b: bool, p: *Items<X, N>, count: i32)
    req if b { true } else { true } &*& all_items::<X, N>(p, count) &*& 0 < int_of_const(typeid(N)) &*& std::mem::size_of::<X>() != 0;
    ens all_items::<X, N>(p, count);
{
    open all_items::<X, N>(p, count);
    if count > 0 { all_items_ok::<X, N>(b, p + 1, count - 1); }
    close all_items::<X, N>(p, count);
}

@*/

fn main() {}
