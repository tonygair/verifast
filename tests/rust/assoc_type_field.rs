// A struct field whose type is a projection on a trait of the crate (`<P as Tr>::A`, including a
// generic associated type). VeriFast needs the typeid function of the projection type
// (`Tr::A_typeid`), which is now declared for each associated type of each trait of the crate, and
// the struct's sizedness, which is not known to be Sized when its last field is a projection.

trait Tr {
    type A;
    type G<'a>;
}

struct S<P: Tr> {
    n: usize,
    x: <P as Tr>::A,
}

struct T<'a, P: Tr>(<P as Tr>::G<'a>, usize);

unsafe fn get_n<P: Tr>(s: *const S<P>) -> usize
//@ req (*s).n |-> ?n;
//@ ens (*s).n |-> n &*& result == n;
{
    (*s).n
}

unsafe fn set_n<P: Tr>(s: *mut S<P>, v: usize)
//@ req (*s).n |-> _;
//@ ens (*s).n |-> v;
{
    (*s).n = v;
}

unsafe fn get_1<'a, P: Tr>(t: *const T<'a, P>) -> usize
//@ req (*t).1 |-> ?n;
//@ ens (*t).1 |-> n &*& result == n;
{
    (*t).1
}

unsafe fn set_get_n<P: Tr>(s: *mut S<P>) -> usize
//@ req (*s).n |-> _;
//@ ens (*s).n |-> 5 &*& result == 5;
{
    set_n(s, 5);
    get_n(s)
}

unsafe fn set_get_n_wrong<P: Tr>(s: *mut S<P>) -> usize
//@ req (*s).n |-> _;
//@ ens (*s).n |-> 5 &*& result == 6; //~should_fail
{
    set_n(s, 5);
    get_n(s)
}

fn main() {}
