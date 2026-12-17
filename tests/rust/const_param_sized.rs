// A const parameter N of a fn can be used where a ghost type parameter has to be Sized, as a constant can. So the lemmas about `[T; N]` work in generic code.

/*@

lem maybe_unsized<T: ?Sized>()
    req true;
    ens true;
{}

lem only_sized<T>()
    req true;
    ens true;
{}

@*/

unsafe fn first<T, const N: usize>(p: *mut [T; N]) -> *mut T
//@ req *p |-> ?a &*& 0 < int_of_const(typeid(N));
//@ ens (p as *T)[..int_of_const(typeid(N))] |-> Array_elems(a) &*& result == p as *T;
//@ on_unwind_ens false;
{
    //@ Array_to_array::<T, N>(p);
    p as *mut T
}

unsafe fn back<T, const N: usize>(p: *mut T) -> *mut [T; N]
//@ req p[..int_of_const(typeid(N))] |-> ?vs &*& 0 < int_of_const(typeid(N));
//@ ens *result |-> Array_of_elems(vs) &*& result == p as *[T; N];
//@ on_unwind_ens false;
{
    //@ array_to_Array::<T, N>(p as *[T; N]);
    p as *mut [T; N]
}

struct S<const N: usize>;

impl<const N: usize> S<N> {
    unsafe fn of_the_impl<const M: i8>()
    //@ req true;
    //@ ens true;
    //@ on_unwind_ens false;
    {
        //@ only_sized::<N>();
        //@ only_sized::<M>();
        //@ only_sized::<3>();
    }
}

unsafe fn callers(p: *mut [u8; 2])
//@ req *p |-> ?a;
//@ ens *p |-> _;
//@ on_unwind_ens false;
{
    let q = first::<u8, 2>(p);
    back::<u8, 2>(q);
    S::<4>::of_the_impl::<-1>();
}

unsafe fn pass_on<T, const K: usize>(p: *mut [T; K])
//@ req *p |-> ?a &*& 0 < int_of_const(typeid(K));
//@ ens (p as *T)[..int_of_const(typeid(K))] |-> Array_elems(a);
//@ on_unwind_ens false;
{
    first::<T, K>(p);
}

// ---- Refused

// A type parameter that may be unsized still is not Sized, also next to a const parameter.
unsafe fn unsized_next_to_const<T: ?Sized, const N: usize>()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    //@ maybe_unsized::<T>();
    //@ only_sized::<N>();
    //@ only_sized::<T>(); //~should_fail
}

// The lemma for arrays of another length.
unsafe fn other_length<T, const N: usize, const M: usize>(p: *mut T)
//@ req p[..int_of_const(typeid(N))] |-> ?vs &*& p as usize % std::mem::align_of::<T>() == 0;
//@ ens *(p as *[T; M]) |-> _;
//@ on_unwind_ens false;
{
    //@ array_to_Array::<T, M>(p as *[T; M]); //~should_fail
}

// An empty array at an address that is not known to be aligned.
unsafe fn may_be_empty<T, const N: usize>(p: *mut T)
//@ req p[..int_of_const(typeid(N))] |-> ?vs;
//@ ens *(p as *[T; N]) |-> _;
//@ on_unwind_ens false;
{
    //@ array_to_Array::<T, N>(p as *[T; N]); //~should_fail
}

unsafe fn not_contradictory<T, const N: usize>(p: *mut [T; N])
//@ req *p |-> ?a;
//@ ens false; //~should_fail
//@ on_unwind_ens false;
{
    //@ Array_to_array::<T, N>(p);
    //@ only_sized::<N>();
}
