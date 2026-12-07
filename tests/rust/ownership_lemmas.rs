// lifetime_inclusion_static, close_ref_mut_own for slices (G123), close_tuple_3_own, and sharing a cmp::Ordering (G178)

//@ use std::cmp::Ordering;

/*@

lem any_in_static(k: lifetime_t)
    req true;
    ens lifetime_inclusion(k, 'static) == true;
{
    lifetime_inclusion_static(k);
}

lem static_in_any(k: lifetime_t)
    req true;
    ens lifetime_inclusion('static, k) == true; //~should_fail
{
    lifetime_inclusion_static(k);
}

lem slice_mut_own<'a>(t: thread_id_t, l: &'a mut [u8])
    req full_borrow('a, <[u8]>.full_borrow_content(t, l));
    ens <&'a mut [u8]>.own(t, l);
{
    close_ref_mut_own::<'a, [u8]>(t, l);
}

lem tuple_needs_all<A, B, C>(t: thread_id_t, v: (A, B, C))
    req <A>.own(t, v.0) &*& <B>.own(t, v.1);
    ens <(A, B, C)>.own(t, v) &*& <C>.own(t, v.2);
{
    close_tuple_3_own::<A, B, C>(t, v); //~should_fail
}

lem ordering_share_is_a_borrow(k: lifetime_t, t: thread_id_t, l: *Ordering)
    req [_](<Ordering>.share(k, t, l));
    ens [_]frac_borrow(k, std::cmp::Ordering_full_borrow_content(t, l));
{
    open std::cmp::Ordering_share(k, t, l);
}

@*/

fn main() {}
