// An array type whose length is a const generic parameter (`[T; N]`), here as a struct field type and
// as a pointee type. The length is the const parameter N, which VeriFast represents as a type parameter,
// as it does for a const generic argument; its value is `int_of_const(typeid(N))`.

struct A<const N: usize> {
    a: [u8; N],
    n: usize,
}

unsafe fn get_n<const N: usize>(x: *const A<N>) -> usize
//@ req (*x).n |-> ?v;
//@ ens (*x).n |-> v &*& result == v;
{
    (*x).n
}

unsafe fn get_n4(x: *const A<4>) -> usize
//@ req (*x).n |-> ?v;
//@ ens (*x).n |-> v &*& result == v;
{
    get_n::<4>(x)
}

unsafe fn touch<const N: usize>(p: *const [u8; N])
//@ req *p |-> ?v;
//@ ens *p |-> v;
{}

// The field's type is the pointee type [u8; N].
unsafe fn touch_a<const N: usize>(x: *const A<N>)
//@ req (*x).a |-> ?v;
//@ ens (*x).a |-> v;
{
    touch::<N>(&raw const (*x).a);
}

unsafe fn touch_a4(x: *const A<4>)
//@ req (*x).a |-> ?v;
//@ ens (*x).a |-> v;
{
    touch::<4>(&raw const (*x).a);
}

// The size of the field's type is N bytes, for the function's own N.
unsafe fn size_a<const N: usize>(x: *const A<N>)
//@ req (*x).a |-> ?v;
//@ ens (*x).a |-> v;
{
    touch::<N>(&raw const (*x).a);
    //@ assert std::mem::size_of::<[u8; N]>() == int_of_const(typeid(N));
}

// N is not some particular length.
unsafe fn size_a_wrong<const N: usize>(x: *const A<N>)
//@ req (*x).a |-> ?v;
//@ ens (*x).a |-> v;
{
    touch::<N>(&raw const (*x).a);
    //@ assert std::mem::size_of::<[u8; N]>() == 4; //~should_fail
}

fn main() {}
