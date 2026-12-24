// The ownership of `slice::Iter<'a, T>` is defined in std/lib.rsspec: the elements that remain are the rest of a slice that the
// thread shares for 'a. So `s.iter()` gives an owned iterator when the caller shares `s` for 'a (iter_own_from_share, proved), and
// lend_iter_elems and return_iter_elems are proved too.

// The safe `bytes.iter().fold(...)`: the share of `bytes` for 'a gives the owned Iter that fold asks for.
fn fold_bytes<'a>(bytes: &'a [u8]) -> u64 {
    //@ assert thread_token(?t) &*& [?q]lifetime_token('a);
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, bytes);
    //@ close std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceShared('a, t, q));
    let it = bytes.iter/*@::<u8, 'a>@*/();
    //@ open std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), _);
    //@ std::slice::iter_own_from_share::<'a, u8>(it);
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |a, _b| a | 1)
}

// Own, lend, return, own again: for u8, whose share is a borrow of the memory.
fn lend_and_return<'a>(xs: &'a [u8]) {
    //@ assert thread_token(?t) &*& [?q]lifetime_token('a);
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, xs);
    //@ close std::slice::slice_alive::<u8>(xs as *u8, xs.len(), std::slice::SliceShared('a, t, q));
    let it = xs.iter/*@::<u8, 'a>@*/();
    //@ open std::slice::slice_alive::<u8>(xs as *u8, xs.len(), _);
    //@ std::slice::iter_own_from_share::<'a, u8>(it);
    //@ std::slice::lend_iter_elems::<'a, u8>(it);
    //@ std::slice::return_iter_elems::<'a, u8>(it, 0);
    //@ leak <std::slice::Iter<'a, u8>>.own(t, it);
}

// For any T the share alone does not show that the memory is there (for a T with an UnsafeCell it is a nonatomic borrow, which
// unsafe code can open for good and free the memory): neither SliceShared nor lend_iter_elems take it alone.
fn share_alone_any_t<'a, T>(xs: &'a [T]) {
    //@ assert thread_token(?t) &*& [?q]lifetime_token('a);
    //@ close std::slice::slice_alive::<T>(xs as *T, xs.len(), std::slice::SliceShared('a, t, q)); //~should_fail
}

fn lend_alone_any_t<'a, T>(it: std::slice::Iter<'a, T>) {
    //@ assert <std::slice::Iter<'a, T>>.own(?t, it) &*& [?q]lifetime_token('a);
    //@ std::slice::lend_iter_elems::<'a, T>(it); //~should_fail
}

// The share must be for the Iter's own 'a: one for 'a does not give an Iter<'static>.
fn outlive<'a>(bytes: &'a [u8]) {
    //@ assert thread_token(?t) &*& [?q]lifetime_token('a);
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, bytes);
    //@ close std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceShared('a, t, q));
    let it = bytes.iter/*@::<u8, 'static>@*/();
    //@ open std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), _);
    //@ std::slice::iter_own_from_share::<'static, u8>(it); //~should_fail
}

// Nor by closing the definition by hand.
fn outlive_by_hand<'a>(bytes: &'a [u8]) {
    //@ assert thread_token(?t) &*& [?q]lifetime_token('a);
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, bytes);
    //@ close std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceShared('a, t, q));
    let it = bytes.iter/*@::<u8, 'static>@*/();
    //@ open std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), _);
    //@ std::slice::slice_share_length_nonneg::<u8>('a, t, bytes);
    //@ close std::slice::elems_in_shared_slice::<u8>('static, t, bytes, 0, it.as_slice() as *u8, it.as_slice().len()); //~should_fail
}

// A share for a shorter lifetime 'b does not give an Iter<'a>.
fn shorter<'a, 'b>(long: &'a [u8], short: &'b [u8]) where 'a: 'b {
    //@ assert thread_token(?t) &*& [?q]lifetime_token('b);
    //@ std::slice::elems_frac_borrowed_from_share_u8('b, t, short);
    //@ close std::slice::slice_alive::<u8>(short as *u8, short.len(), std::slice::SliceShared('b, t, q));
    let it = short.iter/*@::<u8, 'a>@*/();
    //@ open std::slice::slice_alive::<u8>(short as *u8, short.len(), _);
    //@ std::slice::iter_own_from_share::<'a, u8>(it); //~should_fail
}

// The elements must be the rest of the shared slice: not other memory, and not past its end.
unsafe fn other_memory<'a>(bytes: &'a [u8], other: std::slice::Iter<'a, u8>)
//@ req thread_token(?t) &*& [_](<[u8]>.share)('a, t, bytes);
//@ ens thread_token(t);
{
    //@ std::slice::slice_share_length_nonneg::<u8>('a, t, bytes);
    //@ close std::slice::elems_in_shared_slice::<u8>('a, t, bytes, 0, other.as_slice() as *u8, other.as_slice().len()); //~should_fail
}

unsafe fn past_the_end<'a>(bytes: &'a [u8], other: std::slice::Iter<'a, u8>)
//@ req thread_token(?t) &*& [_](<[u8]>.share)('a, t, bytes) &*& other.as_slice() as *u8 == bytes as *u8 + bytes.len() + 1 &*& other.as_slice().len() == 0;
//@ ens thread_token(t);
{
    //@ std::slice::slice_share_length_nonneg::<u8>('a, t, bytes);
    //@ close std::slice::elems_in_shared_slice::<u8>('a, t, bytes, bytes.len() + 1, other.as_slice() as *u8, 0); //~should_fail
}

// OwnerAccess needs the lifetime token.
/*@
lem lent_without_token<'a>(t: thread_id_t, it: std::slice::Iter<'a, u8>)
    req <std::slice::Iter<'a, u8>>.own(t, it);
    ens true;
{
    open std::slice::Iter_own::<'a, u8>()(t, it);
    close std::slice::iter_elems_lent::<u8>('a, t, 1/2, it.as_slice() as *u8, it.as_slice().len()); //~should_fail
}
@*/

// The share is for thread t only.
/*@
lem other_thread<'a>(t: thread_id_t, t2: thread_id_t, s: *[std::cell::Cell<u8>], it: std::slice::Iter<'a, std::cell::Cell<u8>>)
    req [_](<[std::cell::Cell<u8>]>.share)('a, t, s) &*& it.as_slice() == s;
    ens true;
{
    std::slice::slice_share_length_nonneg::<std::cell::Cell<u8>>('a, t, s);
    close std::slice::elems_in_shared_slice::<std::cell::Cell<u8>>('a, t2, s, 0, it.as_slice() as *std::cell::Cell<u8>, it.as_slice().len()); //~should_fail
}
@*/

// What the definition gives is a share: no write access.
fn no_write<'a>(bytes: &'a [u8]) {
    //@ assert thread_token(?t) &*& [?q]lifetime_token('a);
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, bytes);
    //@ close std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceShared('a, t, q));
    let it = bytes.iter/*@::<u8, 'a>@*/();
    //@ open std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), _);
    //@ std::slice::iter_own_from_share::<'a, u8>(it);
    //@ open std::slice::Iter_own::<'a, u8>()(t, it);
    if bytes.len() > 0 {
        unsafe { *(bytes.as_ptr() as *mut u8) = 1; } //~should_fail
    }
}

fn main() {}
