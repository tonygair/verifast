// SOUNDNESS (G418): after `open_enum_variant(e)`, the variant of e says nothing about the tag of another enum type that is read at the same address.

pub enum I { X(u8), Y(u8) }
pub enum O { Only(I) }

unsafe fn inner(o: *mut O) -> bool
//@ req *o |-> O::Only(I::Y(?x));
//@ ens *o |-> O::Only(I::Y(x)) &*& result == true;
{
    //@ open_enum_variant(o);
    let r = match *(o as *mut I) { I::X(_) => true, I::Y(_) => false }; //~should_fail
    //@ close_enum_variant(o);
    r
}

#[repr(u8)]
pub enum E1 { A(u8), B(u8), C(u8) }
#[repr(u16)]
pub enum E2 { X, Y }
#[repr(u8)]
pub enum E3 { X(u8), Y(u8) }

unsafe fn other_repr(e: *mut E1) -> bool
//@ req *e |-> E1::B(?x);
//@ ens *e |-> E1::B(x) &*& result == true;
{
    //@ open_enum_variant(e);
    let r = match *(e as *mut E2) { E2::X => false, E2::Y => true }; //~should_fail
    //@ close_enum_variant(e);
    r
}

unsafe fn fewer_variants(e: *mut E1) -> bool
//@ req *e |-> E1::C(?x);
//@ ens *e |-> E1::C(x);
{
    //@ open_enum_variant(e);
    let r = match *(e as *mut E3) { E3::X(_) => false, E3::Y(_) => true }; //~should_fail
    //@ close_enum_variant(e);
    r
}

// Honest twins

unsafe fn inner_by_field(o: *mut O) -> bool
//@ req *o |-> O::Only(I::Y(?x));
//@ ens *o |-> O::Only(I::Y(x)) &*& result == false;
{
    //@ open_enum_variant(o);
    let r = match *o { O::Only(ref mut i) => match *i { I::X(_) => true, I::Y(_) => false } };
    //@ close_enum_variant(o);
    r
}

unsafe fn same_type_cast(e: *mut E1) -> bool
//@ req *e |-> E1::B(?x);
//@ ens *e |-> E1::B(x) &*& result == true;
{
    //@ open_enum_variant(e);
    let r = match *(e as *mut u8 as *mut E1) { E1::A(_) => false, E1::B(_) => true, E1::C(_) => false };
    //@ close_enum_variant(e);
    r
}

fn main() {}
