// Casting between pointers to types that end in the same, possibly unsized, type parameter (as alloc::sync does between `*const T` and
// `*mut ArcInner<T>`) does not change the pointer: not its address, its provenance or its metadata.

#[repr(C)]
struct Inner<T: ?Sized> {
    count: usize,
    data: T,
}

struct Outer<T: ?Sized> {
    a: u8,
    inner: Inner<T>,
}

struct Other<U, T: ?Sized> {
    u: U,
    data: T,
}

unsafe fn to_inner<T: ?Sized>(p: *const T) -> *mut Inner<T>
//@ req true;
//@ ens result as pointer == p as pointer;
{
    p as *mut Inner<T>
}

unsafe fn from_inner<T: ?Sized>(p: *mut Inner<T>) -> *const T
//@ req true;
//@ ens result as pointer == p as pointer;
{
    p as *const T
}

// Nested structs.
unsafe fn to_outer<T: ?Sized>(p: *const T) -> *mut Outer<T>
//@ req true;
//@ ens result as pointer == p as pointer;
{
    p as *mut Outer<T>
}

unsafe fn inner_to_other<U, T: ?Sized>(p: *const Inner<T>) -> *const Other<U, T>
//@ req true;
//@ ens result as pointer == p as pointer;
{
    p as *const Other<U, T>
}

// A Sized T.
unsafe fn sized<T>(p: *const T) -> *mut Inner<T>
//@ req true;
//@ ens result as pointer == p as pointer &*& (result as pointer).metadata == pointer_metadata_none;
{
    p as *mut Inner<T>
}

// A slice tail: the length is kept.
unsafe fn slice(p: *const [u16]) -> *mut Inner<[u16]>
//@ req true;
//@ ens result as pointer == p as pointer;
{
    p as *mut Inner<[u16]>
}

unsafe fn slice_via_generic(p: *const [u16]) -> *mut Inner<[u16]>
//@ req true;
//@ ens result as pointer == p as pointer;
{
    to_inner::<[u16]>(p)
}

// The metadata is not dropped.
unsafe fn metadata_not_none<T: ?Sized>(p: *const T) -> *mut Inner<T>
//@ req true;
//@ ens (result as pointer).metadata == pointer_metadata_none; //~should_fail
{
    p as *mut Inner<T>
}

// Casting to a thin pointer does drop it.
unsafe fn to_thin<T: ?Sized>(p: *const T) -> *const u8
//@ req true;
//@ ens result as pointer == p as pointer; //~should_fail
{
    p as *const u8
}

/*@

// Two different tails. (rustc rejects such a cast in real code, but ghost code can express it.)
lem different_tails<T: ?Sized, U: ?Sized>(p: *T)
    req true;
    ens true;
{
    assert (p as *Inner<U>) as pointer == p as pointer; //~should_fail
}

// Only the last field counts: the tail of Other<U, T> is T, not U.
lem not_the_last_field<U, T: ?Sized>(p: *Inner<T>)
    req true;
    ens true;
{
    assert (p as *Other<T, U>) as pointer == p as pointer; //~should_fail
}

@*/

fn main() {}
