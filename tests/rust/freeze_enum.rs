// verifast_options{ignore_unwind_paths}

// is_Freeze_default_share for an enum of the crate whose fields are all integers, bool, char, raw pointers or shared references, and
// share_full_borrow_Freeze: a share from a part of the permission.

#![allow(dead_code)]

use std::cell::{Cell, UnsafeCell};

pub enum Part<'a> { Zero(usize), Num(u16), Copy(&'a [u8]) }
enum Plain { A, B(bool, char), C { p: *mut u8, r: &'static Cell<u8> } }

struct S { v: u8 }
enum WithStruct { A(S) }
enum WithEnum { A(Plain) }
enum WithUnsafeCell { A(u8), B(UnsafeCell<u8>) }
enum WithCell { A(Cell<u8>) }
enum WithMut<'a> { A(&'a mut u8) }
enum WithTuple { A((u8, UnsafeCell<u8>)) }
enum Generic<T> { A(u8), B(*const T) }
enum GenericConst<const N: usize> { A(u8) }
type Alias = UnsafeCell<u8>;
enum WithAlias { A(Alias) }

// VeriFast only knows the types that a fn mentions.
unsafe fn mention(_: *const Plain, _: *const S, _: *const WithStruct, _: *const WithEnum, _: *const WithUnsafeCell, _: *const WithCell, _: *const WithMut<'static>,
    _: *const WithTuple, _: *const Generic<u8>, _: *const GenericConst<1>, _: *const WithAlias)
//@ req true;
//@ ens true;
{}

/*@

lem part<'a>()
    req true;
    ens is_Freeze_default_share(typeid(Part<'a>)) == true;
{}

lem plain()
    req true;
    ens is_Freeze_default_share(typeid(Plain)) == true;
{}

lem with_struct()
    req true;
    ens is_Freeze_default_share(typeid(WithStruct)) == true; //~should_fail
{}

lem with_enum()
    req true;
    ens is_Freeze_default_share(typeid(WithEnum)) == true; //~should_fail
{}

lem with_unsafe_cell()
    req true;
    ens is_Freeze_default_share(typeid(WithUnsafeCell)) == true; //~should_fail
{}

lem with_cell()
    req true;
    ens is_Freeze_default_share(typeid(WithCell)) == true; //~should_fail
{}

lem with_mut<'a>()
    req true;
    ens is_Freeze_default_share(typeid(WithMut<'a>)) == true; //~should_fail
{}

lem with_tuple()
    req true;
    ens is_Freeze_default_share(typeid(WithTuple)) == true; //~should_fail
{}

lem with_alias()
    req true;
    ens is_Freeze_default_share(typeid(WithAlias)) == true; //~should_fail
{}

lem generic()
    req true;
    ens is_Freeze_default_share(typeid(Generic<u8>)) == true; //~should_fail
{}

lem a_struct()
    req true;
    ens is_Freeze_default_share(typeid(S)) == true; //~should_fail
{}

// A struct cannot get the fact from an enum either: their typeids are not known to be equal.
lem struct_is_enum()
    req true;
    ens typeid(S) == typeid(Plain); //~should_fail
{}

lem generic_const()
    req true;
    ens is_Freeze_default_share(typeid(GenericConst<1>)) == true; //~should_fail
{}

lem an_integer()
    req true;
    ens is_Freeze_default_share(typeid(u8)) == true; //~should_fail
{}

// Half of the permission is enough for a share.
lem share_half<'a>(k: lifetime_t, t: thread_id_t, l: *Part<'a>)
    nonghost_callers_only
    req type_interp::<Part<'a>>() &*& [?q]lifetime_token(k) &*& [1/2](*l |-> ?v) &*& <Part<'a>>.own(t, v);
    ens type_interp::<Part<'a>>() &*& [q]lifetime_token(k) &*& [_](<Part<'a>>.share)(k, t, l) &*& borrow_end_token(k, Freeze_borrow_content::<Part<'a>>(t, l, 1/2));
{
    close Freeze_borrow_content::<Part<'a>>(t, l, 1/2)();
    borrow(k, Freeze_borrow_content::<Part<'a>>(t, l, 1/2));
    share_full_borrow_Freeze::<Part<'a>>(k, t, l, 1/2);
}

lem without_the_fact<T>(k: lifetime_t, t: thread_id_t, l: *T)
    nonghost_callers_only
    req type_interp::<T>() &*& [?q]lifetime_token(k) &*& full_borrow(k, Freeze_borrow_content::<T>(t, l, 1/2));
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_](<T>.share)(k, t, l);
{
    share_full_borrow_Freeze::<T>(k, t, l, 1/2); //~should_fail
}

// is_Freeze, which a `T: Freeze` bound gives, is not enough.
lem with_is_Freeze_only<T>(k: lifetime_t, t: thread_id_t, l: *T)
    nonghost_callers_only
    req type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& [?q]lifetime_token(k) &*& full_borrow(k, Freeze_borrow_content::<T>(t, l, 1/2));
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_](<T>.share)(k, t, l);
{
    share_full_borrow_Freeze::<T>(k, t, l, 1/2); //~should_fail
}

// And the other way round: T8 still needs a bound.
lem no_is_Freeze<'a>()
    req true;
    ens is_Freeze(typeid(Part<'a>)) == true; //~should_fail
{}

lem no_permission<'a>(k: lifetime_t, t: thread_id_t, l: *Part<'a>)
    nonghost_callers_only
    req type_interp::<Part<'a>>() &*& [?q]lifetime_token(k) &*& full_borrow(k, Freeze_borrow_content::<Part<'a>>(t, l, 0));
    ens type_interp::<Part<'a>>() &*& [q]lifetime_token(k) &*& [_](<Part<'a>>.share)(k, t, l);
{
    share_full_borrow_Freeze::<Part<'a>>(k, t, l, 0); //~should_fail
}

@*/

unsafe fn needs_freeze<T>(_x: *const T)
//@ req is_Freeze_default_share(typeid(T)) == true;
//@ ens true;
{}

unsafe fn cell_of_part<'a>(x: *const Cell<Part<'a>>)
//@ req true;
//@ ens true;
{
    needs_freeze(x); //~should_fail
}

// LIMIT: this one does have the fact, because UnsafeCell<Part> is the same type as Part for VeriFast.
// TODO (G266, stage 3): when UnsafeCell has a type of its own, this call has to be refused (should_fail), as for Cell.
unsafe fn unsafe_cell_of_part<'a>(x: *const UnsafeCell<Part<'a>>)
//@ req true;
//@ ens true;
{
    needs_freeze(x);
}

// So it can be shared in this way too. A share of it does not allow a write.
unsafe fn write_shared_cell<'a>(c: *mut UnsafeCell<Part<'a>>)
//@ req thread_token(?t) &*& [?q]lifetime_token(?k) &*& [_](<Part<'a>>.share)(k, t, c as *Part<'a>);
//@ ens true;
{
    *(c as *mut Part<'a>) = Part::Zero(1); //~should_fail
}

// A write with the half that is left.
unsafe fn write_with_the_rest<'a>(l: *mut Part<'a>)
//@ req thread_token(?t) &*& *l |-> ?v &*& <Part<'a>>.own(t, v);
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ produce_type_interp::<Part<'a>>();
    //@ share_half::<'a>(k, t, l);
    *l = Part::Zero(1); //~should_fail
}

fn main() {}
