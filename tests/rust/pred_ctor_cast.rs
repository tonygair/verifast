// A type parameter of a predicate constructor is Sized, as one of a predicate or lemma is, so a pointer cast in its
// body (here `l as *T` with `l: *Plain<T>`) means the same as the same cast in a lemma.

pub struct Plain<T> {
    v: T,
}

/*@

pred_ctor plain_slot<T>(l: *Plain<T>)(;) = *(l as *T) |-> ?_;

lem plain_close<T>(l: *Plain<T>)
    req *(l as *T) |-> ?v;
    ens plain_slot::<T>(l)();
{
    close plain_slot::<T>(l)();
}

lem plain_open<T>(l: *Plain<T>)
    req plain_slot::<T>(l)();
    ens *(l as *T) |-> ?v;
{
    open plain_slot::<T>(l)();
}

// The chunk must still be there: a chunk at another address does not do.
lem plain_close_wrong<T>(l: *Plain<T>, m: *Plain<T>)
    req *(m as *T) |-> ?v &*& l != m;
    ens plain_slot::<T>(l)();
{
    close plain_slot::<T>(l)(); //~should_fail
}

@*/

fn main() {}
