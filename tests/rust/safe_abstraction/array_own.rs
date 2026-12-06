// verifast_options{ignore_unwind_paths}

// <char>.{own,share} and <[T; N]>.{own,share} (bin/rust/rust_belt/general.rsspec, bin/rust/prelude_core.rsspec): the
// ownership of a char, of a [char; N], of a &[char; N] and of a &[char] does not depend on the thread.

/*@

lem foreach_char_send(t0: thread_id_t, t1: thread_id_t, cs: list<char>)
    req foreach(cs, own::<char>(t0));
    ens foreach(cs, own::<char>(t1));
{
    open foreach(cs, own::<char>(t0));
    match cs {
        nil => {}
        cons(c, cs0) => {
            open own::<char>(t0)(c);
            open char_own(t0, c);
            close char_own(t1, c);
            close own::<char>(t1)(c);
            foreach_char_send(t0, t1, cs0);
        }
    }
    close foreach(cs, own::<char>(t1));
}

lem char_array_send<N>(t0: thread_id_t, t1: thread_id_t, v: [char; N])
    req <[char; N]>.own(t0, v);
    ens <[char; N]>.own(t1, v);
{
    open Array_own::<char, N>()(t0, v);
    foreach_char_send(t0, t1, Array_elems::<char, N>(v));
    close Array_own::<char, N>()(t1, v);
}

lem char_share_sync(k: lifetime_t, t0: thread_id_t, t1: thread_id_t, l: *char)
    req [_]char_share(k, t0, l);
    ens [_]char_share(k, t1, l);
{
    open char_share(k, t0, l);
    produce_lem_ptr_chunk implies_frac(char_full_borrow_content(t0, l), char_full_borrow_content(t1, l))() {
        open [?f]char_full_borrow_content(t0, l)();
        open [f]char_own(t0, ?c);
        close [f]char_own(t1, c);
        close [f]char_full_borrow_content(t1, l)();
    }{
        produce_lem_ptr_chunk implies_frac(char_full_borrow_content(t1, l), char_full_borrow_content(t0, l))() {
            open [?f]char_full_borrow_content(t1, l)();
            open [f]char_own(t1, ?c);
            close [f]char_own(t0, c);
            close [f]char_full_borrow_content(t0, l)();
        }{
            frac_borrow_implies(k, char_full_borrow_content(t0, l), char_full_borrow_content(t1, l));
        }
    }
    close char_share(k, t1, l);
    leak char_share(k, t1, l);
}

lem char_array_share_sync(k: lifetime_t, t0: thread_id_t, t1: thread_id_t, l: *char, n: i32)
    req [_]array_share::<char>(k, t0, l, n) &*& 0 <= n;
    ens [_]array_share::<char>(k, t1, l, n);
{
    open array_share::<char>(k, t0, l, n);
    if n != 0 {
        char_share_sync(k, t0, t1, l);
        char_array_share_sync(k, t0, t1, l + 1, n - 1);
    }
    close array_share::<char>(k, t1, l, n);
    leak array_share::<char>(k, t1, l, n);
}

lem char_array_ref_send<'b, N>(t0: thread_id_t, t1: thread_id_t, r: &'b [char; N])
    req <&'b [char; N]>.own(t0, r) &*& 0 <= int_of_const(typeid(N));
    ens <&'b [char; N]>.own(t1, r);
{
    open Shared_ref_own::<'b, [char; N]>()(t0, r);
    open Array_share::<char, N>()('b, t0, r);
    char_array_share_sync('b, t0, t1, r as *char, int_of_const(typeid(N)));
    assert [?f]array_share::<char>('b, t1, _, _);
    close [f]Array_share::<char, N>()('b, t1, r);
    leak [f]Array_share::<char, N>()('b, t1, r);
    close Shared_ref_own::<'b, [char; N]>()(t1, r);
}

lem char_slice_ref_send<'b>(t0: thread_id_t, t1: thread_id_t, r: &'b [char])
    req <&'b [char]>.own(t0, r) &*& 0 <= r.len();
    ens <&'b [char]>.own(t1, r);
{
    open Shared_ref_own::<'b, [char]>()(t0, r);
    open slice_share::<char>()('b, t0, r);
    char_array_share_sync('b, t0, t1, strip_pointer_metadata(r as pointer) as *char, r.len());
    assert [?f]array_share::<char>('b, t1, _, _);
    close [f]slice_share::<char>()('b, t1, r);
    leak [f]slice_share::<char>()('b, t1, r);
    close Shared_ref_own::<'b, [char]>()(t1, r);
}

lem shared_ref_own_wrong<'b>(t: thread_id_t, r: &'b char)
    req <&'b char>.own(t, r);
    ens true;
{
    open Shared_ref_own::<'b, char>()(t, r);
    assert false; //~should_fail
}

// The definitions are not contradictory, and say something.
lem char_array_own_wrong<N>(t0: thread_id_t, v: [char; N])
    req <[char; N]>.own(t0, v);
    ens true;
{
    open Array_own::<char, N>()(t0, v);
    assert false; //~should_fail
}

lem char_own_wrong(t: thread_id_t, c: char)
    req true;
    ens <char>.own(t, c);
{
    close char_own(t, c); //~should_fail
}

@*/

fn main() {}
