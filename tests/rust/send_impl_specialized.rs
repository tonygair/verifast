// verifast_options{skip_specless_fns}

// `unsafe impl Send` for some instantiations of a struct only, as in alloc::collections::btree::node.

use std::marker::PhantomData;

enum Owned {}
struct Mut<'a>(PhantomData<&'a mut ()>);

struct NodeRef<B, K> {
    node: *mut K,
    marker: PhantomData<B>,
}

unsafe impl<K: Send> Send for NodeRef<Owned, K> {}
unsafe impl<K: Send> Send for NodeRef<Mut<'_>, K> {}

/*@

// Both impls have K: Send, so a NodeRef that is Send has a K that is Send.
lem NodeRef_Send_K<B, K>()
    req is_Send(typeid(NodeRef<B, K>)) == true;
    ens is_Send(typeid(K)) == true;
{}

// The impls say nothing about B.
lem NodeRef_Send_B<B, K>()
    req is_Send(typeid(NodeRef<B, K>)) == true;
    ens is_Send(typeid(B)) == true; //~should_fail
{}

// A NodeRef is not always Send.
lem NodeRef_always_Send<B, K>()
    req true;
    ens is_Send(typeid(NodeRef<B, K>)) == true; //~should_fail
{}

@*/

// The params in another order than the struct's: the map goes by position, not by name or order.
struct Pair<A, B> {
    a: *mut A,
    b: *mut B,
}

unsafe impl<B: Send, A> Send for Pair<A, B> {}

/*@

lem Pair_Send_B<A, B>()
    req is_Send(typeid(Pair<A, B>)) == true;
    ens is_Send(typeid(B)) == true;
{}

lem Pair_Send_A<A, B>()
    req is_Send(typeid(Pair<A, B>)) == true;
    ens is_Send(typeid(A)) == true; //~should_fail
{}

@*/

// If any impl lacks the condition, it does not follow.
struct Either<M, T> {
    t: *mut T,
    marker: PhantomData<M>,
}

unsafe impl<T: Send> Send for Either<u8, T> {}
unsafe impl<T: Sync> Send for Either<u16, T> {}

/*@

lem Either_Send_T<M, T>()
    req is_Send(typeid(Either<M, T>)) == true;
    ens is_Send(typeid(T)) == true; //~should_fail
{}

@*/

fn main() {}
