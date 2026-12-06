// For bool and the integer types, <T>.share(k, t, l) is a fractured borrow of the full borrow content
// (general.rsspec), so generic code (e.g. array_share::<u8>, used by <[u8]>.share) can reach the value.

/*@

lem u8_share_open(k: lifetime_t, t: thread_id_t, l: *u8)
    req [_](<u8>.share)(k, t, l);
    ens [_]frac_borrow(k, u8_full_borrow_content(t, l));
{
    open u8_share(k, t, l);
}

lem u8_share_close(k: lifetime_t, t: thread_id_t, l: *u8)
    req [_]frac_borrow(k, u8_full_borrow_content(t, l));
    ens [_](<u8>.share)(k, t, l);
{
    close u8_share(k, t, l);
    leak u8_share(k, t, l);
}

lem i64_share_open(k: lifetime_t, t: thread_id_t, l: *i64)
    req [_](<i64>.share)(k, t, l);
    ens [_]frac_borrow(k, i64_full_borrow_content(t, l));
{
    open i64_share(k, t, l);
}

lem usize_share_open(k: lifetime_t, t: thread_id_t, l: *usize)
    req [_](<usize>.share)(k, t, l);
    ens [_]frac_borrow(k, usize_full_borrow_content(t, l));
{
    open usize_share(k, t, l);
}

lem bool_share_open(k: lifetime_t, t: thread_id_t, l: *bool)
    req [_](<bool>.share)(k, t, l);
    ens [_]frac_borrow(k, bool_full_borrow_content(t, l));
{
    open bool_share(k, t, l);
}

// The first element of a shared byte slice, through the generic array_share.
lem first_byte_share(k: lifetime_t, t: thread_id_t, l: *u8, n: usize)
    req [_]array_share::<u8>(k, t, l, n) &*& 1 <= n;
    ens [_]frac_borrow(k, u8_full_borrow_content(t, l));
{
    open array_share::<u8>(k, t, l, n);
    open u8_share(k, t, l);
}

// The share is tied to its lifetime.
lem u8_share_other_lifetime(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *u8)
    req [_](<u8>.share)(k, t, l);
    ens [_]frac_borrow(k1, u8_full_borrow_content(t, l)); //~should_fail
{
    open u8_share(k, t, l);
}

@*/

// Reading through a share needs the lifetime to be alive.
unsafe fn read_shared(x: *const u8) -> u8
//@ req [_](<u8>.share)(?k, ?t, x) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    //@ open u8_share(k, t, x);
    //@ let f = open_frac_borrow(k, u8_full_borrow_content(t, x), q);
    //@ open [f]u8_full_borrow_content(t, x)();
    let v = *x;
    //@ close [f]u8_full_borrow_content(t, x)();
    //@ close_frac_borrow(f, u8_full_borrow_content(t, x));
    v
}

unsafe fn read_shared_no_token(x: *const u8) -> u8
//@ req [_](<u8>.share)(?k, ?t, x);
//@ ens true;
{
    //@ open u8_share(k, t, x);
    //@ let f = open_frac_borrow(k, u8_full_borrow_content(t, x), 1/2); //~should_fail
    //@ open [f]u8_full_borrow_content(t, x)();
    *x
}

// A share says nothing about the value.
unsafe fn read_shared_value(x: *const u8) -> u8
//@ req [_](<u8>.share)(?k, ?t, x) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k) &*& result == 0; //~should_fail
{
    //@ open u8_share(k, t, x);
    //@ let f = open_frac_borrow(k, u8_full_borrow_content(t, x), q);
    //@ open [f]u8_full_borrow_content(t, x)();
    let v = *x;
    //@ close [f]u8_full_borrow_content(t, x)();
    //@ close_frac_borrow(f, u8_full_borrow_content(t, x));
    v
}

fn main() {}
