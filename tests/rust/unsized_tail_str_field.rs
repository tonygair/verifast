// Attack A1c (2026-12-23), now refused: init_ref_share stays Sized-only. When it was `T: ?Sized` (9fde9a06), at T = str the share (str_share) said nothing about the address when the string is
// empty, and a share of an empty string can be made from nothing (mk_array of 0 bytes, borrowed). A struct whose only field is a `str`
// then gets a null reference through close_ref_initialized_T.

pub struct T {
    s: str,
}

/*@
pred <T>.own(t, v) = true;
@*/

// UB: a null `&T`.
unsafe fn null_t<'a>(x: *const T) -> *const T
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& x as *u8 as usize == 0 &*& ptr_len(x) == 0;
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ let p = precreate_ref(x);
    //@ open_ref_init_perm_T(p);
    //@ let xs = &(*x).s;
    //@ let ps = &(*p).s;
    //@ close array::<u8>(xs as *u8, 0, []);
    //@ close mk_array::<u8>(xs as *u8, 0, [])();
    //@ borrow('a, mk_array::<u8>(xs as *u8, 0, []));
    //@ full_borrow_into_frac('a, mk_array::<u8>(xs as *u8, 0, []));
    //@ leak borrow_end_token(_, _);
    //@ close exists::<list<u8>>([]);
    //@ close str_share('a, t, xs);
    //@ leak str_share('a, t, xs);
    //@ produce_type_interp::<str>();
    //@ init_ref_share::<str>('a, t, ps);
    //@ leak type_interp::<str>();
    //@ let fr = open_frac_borrow('a, ref_initialized_(ps), q);
    //@ open [fr]ref_initialized_::<str>(ps)();
    //@ close_ref_initialized_T(p, fr);
    let r = unsafe { &*x };
    //@ open_ref_initialized_T(p);
    //@ close [fr]ref_initialized_::<str>(ps)();
    //@ close_frac_borrow(fr, ref_initialized_(ps));
    r as *const T
}

fn main() {}
