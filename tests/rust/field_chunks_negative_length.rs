// SOUNDNESS (G374): two chunks for a field have different addresses only if the field has bytes, and only then do the fractions of the chunks at one address add up to
// at most 1. In ghost code, the length of an array type can be negative. Then the field does not count as one with bytes, though its size is not 0.
#![allow(dead_code)]

pub struct G<X> { v: X }
pub struct Items<X, const N: usize> { v: [X; N] }
pub struct Grid { v: [[u8; 4]; 3] }
pub struct Pair { a: u32, b: u8 }

/*@
// Without bytes, a chunk can be made from nothing, as often as one likes.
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
    make::<[u8; K]>(p);
    assert false; //~should_fail
}

// The size of the field is 1.
lem two_negatives<K, M>(p: *G<[[u8; K]; M]>)
    req p as usize != 0 &*& pointer_within_limits(p) == true &*& p as usize % std::mem::align_of::<G<[[u8; K]; M]>>() == 0 &*&
        std::mem::size_of::<G<[[u8; K]; M]>>() == 0 &*& int_of_const(typeid(K)) == -1 &*& int_of_const(typeid(M)) == -1;
    ens false;
{
    make::<[[u8; K]; M]>(p);
    make::<[[u8; K]; M]>(p);
    assert false; //~should_fail
}

lem sum<K>(p: *G<[u8; K]>)
    req [2/3](*p).v |-> ?a &*& [2/3](*p).v |-> ?b &*& int_of_const(typeid(K)) < 0;
    ens false;
{
    assert false; //~should_fail
}

lem sum_merge_fractions<K>(p: *G<[u8; K]>, q: *G<[u8; K]>)
    req [2/3](*p).v |-> ?a &*& [2/3](*q).v |-> ?b &*& p == q &*& int_of_const(typeid(K)) < 0;
    ens false;
{
    merge_fractions (*p).v |-> _;
    assert false; //~should_fail
}

// Here the type of the field is filled in only when the predicate is opened.
pred field<X>(p: *G<X>;) = (*p).v |-> _;

lem negative_opened<K>(p: *G<[u8; K]>, q: *G<[u8; K]>)
    req int_of_const(typeid(K)) < 0 &*& field::<[u8; K]>(p) &*& field::<[u8; K]>(q) &*& p as usize == q as usize;
    ens false;
{
    open field::<[u8; K]>(p);
    open field::<[u8; K]>(q);
    assert false; //~should_fail
}

// Written out, a field whose type is a struct is held as another chunk. The predicate holds the chunk for the field itself.
lem negative_in_struct<K>(p: *G<Items<u8, K>>, q: *G<Items<u8, K>>)
    req int_of_const(typeid(K)) < 0 &*& field::<Items<u8, K>>(p) &*& field::<Items<u8, K>>(q) &*& p as usize == q as usize;
    ens false;
{
    open field::<Items<u8, K>>(p);
    open field::<Items<u8, K>>(q);
    assert false; //~should_fail
}

// These are still known.

lem struct_ok(p: *G<Pair>, q: *G<Pair>)
    req field::<Pair>(p) &*& field::<Pair>(q) &*& p as usize == q as usize;
    ens false;
{
    open field::<Pair>(p);
    open field::<Pair>(q);
}

lem length_known_ok<X, N>(p: *Items<X, N>, q: *Items<X, N>)
    req 0 < int_of_const(typeid(N)) &*& std::mem::size_of::<X>() != 0 &*& (*p).v |-> ?a &*& (*q).v |-> ?b;
    ens (*p).v |-> a &*& (*q).v |-> b &*& p as usize != q as usize;
{
}

// The length is known only after the chunks.
lem length_known_later_ok<N>(p: *Items<u8, N>, q: *Items<u8, N>)
    req (*p).v |-> ?a &*& (*q).v |-> ?b &*& 0 < int_of_const(typeid(N));
    ens (*p).v |-> a &*& (*q).v |-> b &*& p as usize != q as usize;
{
}

lem grid_ok(p: *Grid, q: *Grid)
    req (*p).v |-> ?a &*& (*q).v |-> ?b;
    ens (*p).v |-> a &*& (*q).v |-> b &*& p as usize != q as usize;
{
}
@*/

fn main() {}
