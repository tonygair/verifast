// verifast_options{ignore_unwind_paths}

// The share of a plain-shared enum (an enum of the crate without parameters, Freeze, whose fields are bool, char, integers, raw
// pointers or plain structs: structs of the crate with only public fields of these kinds) is defined by the translator:
//     pred E_share(k, t, l) = exists::<E>(?v) &*& [_]frac_borrow(k, mk_points_to::<E>(l, v)) &*& [_](<E>.own)(t, v);
// So a safe fn can read `*e` for `e: &E`. Lines marked should_fail must be refused.

#![allow(dead_code)]

use std::cell::{Cell, UnsafeCell};

pub struct D { pub mant: u64, pub exp: i16, pub inclusive: bool }
pub enum FD { Nan, Infinite, Zero, Finite(D) }

pub enum Sign { Minus, MinusPlus }

struct Private { x: u8 }
pub enum WithPrivate { A(Private), B }
pub enum WithCell { A(Cell<u8>), B }
pub enum WithUnsafeCell { A(u8), B(UnsafeCell<u8>) }
pub enum WithRef { A(&'static u8), B }
pub enum Generic<T> { A(u8), B(*const T) }
pub enum Nested { A(FD), B }

// A safe fn (as in the original) that reads the variant through the shared reference.
pub fn kind(decoded: &FD) -> u8
//@ req [?f](*decoded) |-> ?d;
//@ ens [f](*decoded) |-> d &*& result <= 3;
/*@
safety_proof {
    assert [_](<FD>.share)(?k, _t, decoded) &*& [?q]lifetime_token(k);
    open FD_share(k, _t, decoded);
    assert [_]exists::<FD>(?v);
    let r = open_frac_borrow(k, mk_points_to::<FD>(decoded, v), q);
    open [r]mk_points_to::<FD>(decoded, v)();
    let result = call();
    close [r]mk_points_to::<FD>(decoded, v)();
    close_frac_borrow(r, mk_points_to::<FD>(decoded, v));
    close u8_own(_t, result);
}
@*/
{
    match *decoded {
        FD::Nan => 0,
        FD::Infinite => 1,
        FD::Zero => 2,
        FD::Finite(_) => 3,
    }
}

// The same with the type predicate written as such, and the share of the other type in the match.
pub fn sign_str(sign: Sign, decoded: &FD, negative: bool) -> u8
//@ req [?f](*decoded) |-> ?d;
//@ ens [f](*decoded) |-> d;
/*@
safety_proof {
    assert [_](<FD>.share)(?k, _t, decoded) &*& [?q]lifetime_token(k);
    open (<FD>.share)(k, _t, decoded);
    assert [_]exists::<FD>(?v);
    let r = open_frac_borrow(k, mk_points_to::<FD>(decoded, v), q);
    open [r]mk_points_to::<FD>(decoded, v)();
    leak <Sign>.own(_t, sign) &*& bool_own(_t, negative);
    let result = call();
    close [r]mk_points_to::<FD>(decoded, v)();
    close_frac_borrow(r, mk_points_to::<FD>(decoded, v));
    close u8_own(_t, result);
}
@*/
{
    match (decoded, sign) {
        (FD::Nan, _) => 0,
        (_, Sign::Minus) => if negative { 1 } else { 0 },
        (_, Sign::MinusPlus) => if negative { 1 } else { 2 },
    }
}

unsafe fn mention(_: *const WithPrivate, _: *const WithCell, _: *const WithUnsafeCell, _: *const WithRef, _: *const Generic<u8>,
    _: *const Nested, _: *const UnsafeCell<FD>)
//@ req true;
//@ ens true;
{}

/*@

// A share made from a full borrow, by the general lemma, opens: the definition is what share_full_borrow gives.
lem from_full_borrow(k: lifetime_t, t: thread_id_t, l: *FD)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& *l |-> ?v &*& <FD>.own(t, v);
    ens [q]lifetime_token(k) &*& exists::<FD>(?w) &*& [_]frac_borrow(k, mk_points_to::<FD>(l, w));
{
    produce_type_interp::<FD>();
    close_full_borrow_content::<FD>(t, l);
    borrow(k, <FD>.full_borrow_content(t, l));
    share_full_borrow::<FD>(k, t, l);
    leak type_interp::<FD>();
    leak borrow_end_token(k, _);
    open FD_share(k, t, l);
    assert [_]exists::<FD>(?w);
    close exists::<FD>(w);
}

// The value read is fixed while the share lasts, and its fields are read from it.
lem read_field(k: lifetime_t, t: thread_id_t, l: *FD) -> u64
    nonghost_callers_only
    req [_]FD_share(k, t, l) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k);
{
    open FD_share(k, t, l);
    assert [_]exists::<FD>(?v);
    let r = open_frac_borrow(k, mk_points_to::<FD>(l, v), q);
    open [r]mk_points_to::<FD>(l, v)();
    let w = *l;
    assert w == v;
    let m = match v { FD::Nan => 0, FD::Infinite => 0, FD::Zero => 0, FD::Finite(d) => d.mant };
    close [r]mk_points_to::<FD>(l, v)();
    close_frac_borrow(r, mk_points_to::<FD>(l, v));
    return m;
}

// BAD: the variant is not known.
lem wrong_variant(k: lifetime_t, t: thread_id_t, l: *FD)
    nonghost_callers_only
    req [_]FD_share(k, t, l) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k);
{
    open FD_share(k, t, l);
    assert [_]exists::<FD>(?v);
    let r = open_frac_borrow(k, mk_points_to::<FD>(l, v), q);
    open [r]mk_points_to::<FD>(l, v)();
    assert v == FD::Nan; //~should_fail
    close [r]mk_points_to::<FD>(l, v)();
    close_frac_borrow(r, mk_points_to::<FD>(l, v));
}

// BAD: a field of another variant than the value's: Finite's field of a value that is Zero.
lem other_variant_field(k: lifetime_t, t: thread_id_t, l: *FD)
    nonghost_callers_only
    req [_]FD_share(k, t, l) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k);
{
    open FD_share(k, t, l);
    assert [_]exists::<FD>(?v);
    let r = open_frac_borrow(k, mk_points_to::<FD>(l, v), q);
    open [r]mk_points_to::<FD>(l, v)();
    if v == FD::Zero {
        open_enum_variant_shared(l);
        assert [_]points_to::<D>(_, _); //~should_fail
    }
    close [r]mk_points_to::<FD>(l, v)();
    close_frac_borrow(r, mk_points_to::<FD>(l, v));
}

// BAD: no token for k (it may have ended).
lem dead_lifetime(k: lifetime_t, t: thread_id_t, l: *FD)
    nonghost_callers_only
    req [_]FD_share(k, t, l) &*& [_]lifetime_dead_token(k);
    ens true;
{
    open FD_share(k, t, l);
    assert [_]exists::<FD>(?v);
    let r = open_frac_borrow(k, mk_points_to::<FD>(l, v), 1); //~should_fail
}

// BAD: the read is kept after the token is given back.
lem keep_read(k: lifetime_t, t: thread_id_t, l: *FD)
    nonghost_callers_only
    req [_]FD_share(k, t, l) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_](*l |-> _); //~should_fail
{
    open FD_share(k, t, l);
    assert [_]exists::<FD>(?v);
    let r = open_frac_borrow(k, mk_points_to::<FD>(l, v), q);
    open [r]mk_points_to::<FD>(l, v)();
    close [r]mk_points_to::<FD>(l, v)();
    close_frac_borrow(r, mk_points_to::<FD>(l, v));
}

// BAD: only a part of the bytes is read, so they cannot be written.
lem write(k: lifetime_t, t: thread_id_t, l: *FD)
    nonghost_callers_only
    req [_]FD_share(k, t, l) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k);
{
    open FD_share(k, t, l);
    assert [_]exists::<FD>(?v);
    let r = open_frac_borrow(k, mk_points_to::<FD>(l, v), q);
    open [r]mk_points_to::<FD>(l, v)();
    assert (*l |-> _); //~should_fail
}

// BAD: not plain-shared, so the share stays abstract and has nothing to open.
lem cell(k: lifetime_t, t: thread_id_t, l: *WithCell)
    req [_](<WithCell>.share)(k, t, l);
    ens true;
{
    open (<WithCell>.share)(k, t, l); //~should_fail
}

lem unsafe_cell(k: lifetime_t, t: thread_id_t, l: *WithUnsafeCell)
    req [_](<WithUnsafeCell>.share)(k, t, l);
    ens true;
{
    open (<WithUnsafeCell>.share)(k, t, l); //~should_fail
}

lem unsafe_cell_of_plain(k: lifetime_t, t: thread_id_t, l: *UnsafeCell<FD>)
    req [_](<UnsafeCell<FD>>.share)(k, t, l);
    ens true;
{
    open (<UnsafeCell<FD>>.share)(k, t, l); //~should_fail
}

lem private_struct(k: lifetime_t, t: thread_id_t, l: *WithPrivate)
    req [_](<WithPrivate>.share)(k, t, l);
    ens true;
{
    open (<WithPrivate>.share)(k, t, l); //~should_fail
}

lem shared_ref(k: lifetime_t, t: thread_id_t, l: *WithRef)
    req [_](<WithRef>.share)(k, t, l);
    ens true;
{
    open (<WithRef>.share)(k, t, l); //~should_fail
}

lem generic(k: lifetime_t, t: thread_id_t, l: *Generic<u8>)
    req [_](<Generic<u8>>.share)(k, t, l);
    ens true;
{
    open (<Generic<u8>>.share)(k, t, l); //~should_fail
}

lem nested(k: lifetime_t, t: thread_id_t, l: *Nested)
    req [_](<Nested>.share)(k, t, l);
    ens true;
{
    open (<Nested>.share)(k, t, l); //~should_fail
}

@*/

fn main() {}
