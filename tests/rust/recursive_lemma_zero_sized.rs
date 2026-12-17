// SOUNDNESS (G379): a lemma can call itself if it keeps full permission for a field, since there is less memory for each call. But a field of size 0 has no memory. A
// chunk for it can be made from nothing, so such a lemma need not end.
#![allow(dead_code)]

pub struct G<X> { v: X }
pub struct Z { v: [u8; 0] }
pub struct Node { next: *mut Node }
pub struct Item<X> { v: X, next: *mut Item<X> }
pub struct Only<X> { v: X }

/*@

lem generic<X>(p: *G<X>)
    req p as usize != 0 &*& pointer_within_limits(p) == true &*& p as usize % std::mem::align_of::<G<X>>() == 0 &*& std::mem::size_of::<G<X>>() == 0;
    ens false;
{
    close array_::<u8>(p as *u8, 0, nil);
    from_u8s_::<G<X>>(p);
    open_points_to_(p);
    generic(p); //~should_fail
}

lem empty_array(p: *Z)
    req p as usize != 0 &*& pointer_within_limits(p) == true &*& p as usize % std::mem::align_of::<Z>() == 0 &*& std::mem::size_of::<Z>() == 0;
    ens false;
{
    close array_::<u8>(p as *u8, 0, nil);
    from_u8s_::<Z>(p);
    open_points_to_(p);
    empty_array(p); //~should_fail
}

// Honest lemmas. Each call keeps a field that has bytes.

pred nodes(n: *Node) = if n == 0 { true } else { (*n).next |-> ?next &*& nodes(next) };

lem nodes_ok(n: *Node)
    req nodes(n);
    ens nodes(n);
{
    open nodes(n);
    if n != 0 { nodes_ok((*n).next); }
    close nodes(n);
}

// The predicate is not the first chunk, so only the memory gets smaller.
pred items<X>(n: *Item<X>) = if n == 0 { true } else { (*n).v |-> ?v &*& (*n).next |-> ?next &*& items(next) };

lem items_ok<X>(b: bool, n: *Item<X>)
    req if b { true } else { true } &*& items(n);
    ens items(n);
{
    open items(n);
    if n != 0 { items_ok(b, (*n).next); }
    close items(n);
}

// The only field is generic, and its size is known not to be 0.
pred array_of<X>(n: *Only<X>, count: i32) = if count <= 0 { true } else { (*n).v |-> ?v &*& array_of(n + 1, count - 1) };

lem array_of_ok<X>(b: bool, n: *Only<X>, count: i32)
    req if b { true } else { true } &*& array_of(n, count) &*& std::mem::size_of::<X>() != 0;
    ens array_of(n, count);
{
    open array_of(n, count);
    if count > 0 { array_of_ok(b, n + 1, count - 1); }
    close array_of(n, count);
}

@*/

fn main() {}
