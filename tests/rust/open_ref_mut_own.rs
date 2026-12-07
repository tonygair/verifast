// verifast_options{ignore_unwind_paths}

// open_ref_mut_own: whoever owns a `&'a mut T` has its borrow (G235). It must not give a borrow for another lifetime, type or kind of reference, and
// nothing may make the ownership of a `&mut` from less. Each bad_ is refused; the ok_ next to it differs only in what is wrong.

/*@

lem ok_round_trip<'a, T>(t: thread_id_t, l: &'a mut T)
    req <&'a mut T>.own(t, l);
    ens <&'a mut T>.own(t, l);
{
    open_ref_mut_own::<'a, T>(t, l);
    close_ref_mut_own::<'a, T>(t, l);
}

lem ok_shorter<'a, 'b, T>(t: thread_id_t, l: &'a mut T)
    req <&'a mut T>.own(t, l) &*& lifetime_inclusion('b, 'a) == true;
    ens <&'b mut T>.own(t, l as &'b mut T);
{
    open_ref_mut_own::<'a, T>(t, l);
    full_borrow_mono('a, 'b, <T>.full_borrow_content(t, l));
    close_ref_mut_own::<'b, T>(t, l as &'b mut T);
}

lem bad_longer<'a, 'b, T>(t: thread_id_t, l: &'b mut T)
    req <&'b mut T>.own(t, l) &*& lifetime_inclusion('b, 'a) == true;
    ens <&'a mut T>.own(t, l as &'a mut T);
{
    open_ref_mut_own::<'b, T>(t, l);
    full_borrow_mono('b, 'a, <T>.full_borrow_content(t, l)); //~should_fail
    close_ref_mut_own::<'a, T>(t, l as &'a mut T);
}

lem ok_open_static<T>(t: thread_id_t, l: &'static mut T)
    req <&'static mut T>.own(t, l);
    ens full_borrow('static, <T>.full_borrow_content(t, l));
{
    open_ref_mut_own::<'static, T>(t, l as &'static mut T);
}

lem bad_open_static<'a, T>(t: thread_id_t, l: &'a mut T)
    req <&'a mut T>.own(t, l);
    ens full_borrow('static, <T>.full_borrow_content(t, l));
{
    open_ref_mut_own::<'static, T>(t, l as &'static mut T); //~should_fail
}

lem ok_from_mut<'a, T>(t: thread_id_t, l: &'a mut T)
    req <&'a mut T>.own(t, l);
    ens full_borrow('a, <T>.full_borrow_content(t, l as *T));
{
    open_ref_mut_own::<'a, T>(t, l as &'a mut T);
}

lem bad_from_shared<'a, T>(t: thread_id_t, l: &'a T)
    req <&'a T>.own(t, l);
    ens full_borrow('a, <T>.full_borrow_content(t, l as *T));
{
    open_ref_mut_own::<'a, T>(t, l as &'a mut T); //~should_fail
}

lem ok_same_type<'a>(t: thread_id_t, l: &'a mut bool)
    req <&'a mut bool>.own(t, l);
    ens full_borrow('a, <bool>.full_borrow_content(t, l as *bool));
{
    open_ref_mut_own::<'a, bool>(t, l as *bool as &'a mut bool);
}

lem bad_other_type<'a>(t: thread_id_t, l: &'a mut u8)
    req <&'a mut u8>.own(t, l);
    ens full_borrow('a, <bool>.full_borrow_content(t, l as *bool));
{
    open_ref_mut_own::<'a, bool>(t, l as *bool as &'a mut bool); //~should_fail
}

// Only for a sized T.
lem bad_unsized<'a, T: ?Sized>(t: thread_id_t, l: &'a mut T)
    req <&'a mut T>.own(t, l);
    ens <&'a mut T>.own(t, l);
{
    open_ref_mut_own::<'a, T>(t, l); //~should_fail
    close_ref_mut_own::<'a, T>(t, l);
}

lem bad_slice<'a>(t: thread_id_t, l: &'a mut [u8])
    req <&'a mut [u8]>.own(t, l);
    ens <&'a mut [u8]>.own(t, l);
{
    open_ref_mut_own::<'a, [u8]>(t, l); //~should_fail
    close_ref_mut_own::<'a, [u8]>(t, l);
}

lem ok_other_thread_send<'a, T>(t: thread_id_t, t1: thread_id_t, l: &'a mut T)
    nonghost_callers_only
    req <&'a mut T>.own(t, l) &*& is_Send(typeid(&'a mut T)) == true;
    ens <&'a mut T>.own(t1, l);
{
    produce_type_interp::< &'a mut T>();
    Send::send::< &'a mut T>(t, t1, l);
    leak type_interp::< &'a mut T>();
}

lem bad_other_thread<'a, T>(t: thread_id_t, t1: thread_id_t, l: &'a mut T)
    nonghost_callers_only
    req <&'a mut T>.own(t, l);
    ens <&'a mut T>.own(t1, l);
{
    produce_type_interp::< &'a mut T>();
    Send::send::< &'a mut T>(t, t1, l); //~should_fail
    leak type_interp::< &'a mut T>();
}

lem ok_own_mono_shared<'a, 'b, T>(t: thread_id_t, l: &'a T)
    nonghost_callers_only
    req <&'a T>.own(t, l) &*& lifetime_inclusion('b, 'a) == true;
    ens <&'b T>.own(t, upcast::< &'a T, &'b T>(l));
{
    ref_subtype::<'a, 'b, T>(l);
    produce_type_interp::< &'a T>();
    produce_type_interp::< &'b T>();
    own_mono::< &'a T, &'b T>(t, l);
    leak type_interp::< &'a T>() &*& type_interp::< &'b T>();
}

lem bad_own_mono<'a, 'b, T>(t: thread_id_t, l: &'a mut T)
    nonghost_callers_only
    req <&'a mut T>.own(t, l) &*& lifetime_inclusion('b, 'a) == true;
    ens <&'b mut T>.own(t, upcast::< &'a mut T, &'b mut T>(l));
{
    produce_type_interp::< &'a mut T>();
    produce_type_interp::< &'b mut T>();
    own_mono::< &'a mut T, &'b mut T>(t, l); //~should_fail
    leak type_interp::< &'a mut T>() &*& type_interp::< &'b mut T>();
}

// The fact that ref_subtype gives is about `&`.
lem bad_own_mono_ref_subtype<'a, 'b, T>(t: thread_id_t, l: &'a mut T)
    nonghost_callers_only
    req <&'a mut T>.own(t, l) &*& lifetime_inclusion('b, 'a) == true;
    ens <&'b mut T>.own(t, upcast::< &'a mut T, &'b mut T>(l));
{
    ref_subtype::<'a, 'b, T>(l as *T as &'a T);
    produce_type_interp::< &'a mut T>();
    produce_type_interp::< &'b mut T>();
    own_mono::< &'a mut T, &'b mut T>(t, l); //~should_fail
    leak type_interp::< &'a mut T>() &*& type_interp::< &'b mut T>();
}

lem ok_open<'a, T>(t: thread_id_t, l: &'a mut T)
    nonghost_callers_only
    req <&'a mut T>.own(t, l) &*& [?q]lifetime_token('a);
    ens true;
{
    open_ref_mut_own::<'a, T>(t, l);
    open_full_borrow(q, 'a, <T>.full_borrow_content(t, l));
    open_full_borrow_content::<T>(t, l);
    leak *l |-> _ &*& <T>.own(t, _) &*& close_full_borrow_token(_, _, _);
}

lem bad_false<'a, T>(t: thread_id_t, l: &'a mut T)
    nonghost_callers_only
    req <&'a mut T>.own(t, l) &*& [?q]lifetime_token('a);
    ens false; //~should_fail
{
    open_ref_mut_own::<'a, T>(t, l);
    open_full_borrow(q, 'a, <T>.full_borrow_content(t, l));
    open_full_borrow_content::<T>(t, l);
    leak *l |-> _ &*& <T>.own(t, _) &*& close_full_borrow_token(_, _, _);
}

@*/

// The ownership goes through a call, and must not come back for another lifetime.

unsafe fn id<X>(x: X) -> X
//@ req <X>.own(?t, x);
//@ ens <X>.own(t, result);
{
    x
}

unsafe fn ok_id<'a>(x: Option<&'a mut u8>) -> Option<&'a mut u8>
//@ req <std::option::Option<&'a mut u8>>.own(?t, x);
//@ ens <std::option::Option<&'a mut u8>>.own(t, result);
{
    id/*@::<std::option::Option<&'a mut u8>>@*/(x)
}

unsafe fn bad_id_result<'a>(x: Option<&'a mut u8>) -> Option<&'a mut u8>
//@ req <std::option::Option<&'a mut u8>>.own(?t, x);
//@ ens <std::option::Option<&'static mut u8>>.own(t, result); //~should_fail
{
    id/*@::<std::option::Option<&'a mut u8>>@*/(x)
}

// The type argument is left to VeriFast.
unsafe fn bad_id_inferred<'a>(x: Option<&'a mut u8>) -> Option<&'a mut u8>
//@ req <std::option::Option<&'a mut u8>>.own(?t, x);
//@ ens <std::option::Option<&'static mut u8>>.own(t, result);
{
    id(x) //~should_fail
}

unsafe fn bad_id_static<'a>(x: Option<&'a mut u8>) -> Option<&'a mut u8>
//@ req <std::option::Option<&'a mut u8>>.own(?t, x);
//@ ens <std::option::Option<&'static mut u8>>.own(t, result);
{
    id/*@::<std::option::Option<&'static mut u8>>@*/(x) //~should_fail
}

// A `&mut` behind a `&mut`: the inner borrow can't be taken out while the outer one is closed again.

unsafe fn ok_look_at_inner<'a, 'b>(l: *mut &'b mut u8)
//@ req thread_token(?t) &*& full_borrow('a, <&'b mut u8>.full_borrow_content(t, l)) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& full_borrow('a, <&'b mut u8>.full_borrow_content(t, l)) &*& [q]lifetime_token('a);
{
    //@ open_full_borrow(q, 'a, <&'b mut u8>.full_borrow_content(t, l));
    //@ open_full_borrow_content::< &'b mut u8>(t, l);
    //@ assert *l |-> ?v;
    //@ open_ref_mut_own::<'b, u8>(t, v);
    //@ close_ref_mut_own::<'b, u8>(t, v);
    //@ close_full_borrow_content::< &'b mut u8>(t, l);
    //@ close_full_borrow(<&'b mut u8>.full_borrow_content(t, l));
}

unsafe fn bad_take_inner<'a, 'b>(l: *mut &'b mut u8)
//@ req thread_token(?t) &*& full_borrow('a, <&'b mut u8>.full_borrow_content(t, l)) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& full_borrow('a, <&'b mut u8>.full_borrow_content(t, l)) &*& [q]lifetime_token('a) &*& full_borrow('b, _);
{
    //@ open_full_borrow(q, 'a, <&'b mut u8>.full_borrow_content(t, l));
    //@ open_full_borrow_content::< &'b mut u8>(t, l);
    //@ assert *l |-> ?v;
    //@ open_ref_mut_own::<'b, u8>(t, v);
    //@ close_full_borrow_content::< &'b mut u8>(t, l); //~should_fail
    //@ close_full_borrow(<&'b mut u8>.full_borrow_content(t, l));
}

fn main() {}
