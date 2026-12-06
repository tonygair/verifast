// PROTOTYPE: borrowing a field of an enum variant in place (`match *e { E::A(ref mut x) => .. }`, MIR
// `&mut ((*e) as A).0`). For a non-generic enum whose layout stores the tag apart from every variant's fields
// (rustc's direct tag encoding), `open_enum_variant(e)` splits `*e |-> E::V(x0, ..)` into an `enum_variant(e, i)`
// chunk, which owns the tag, plus one points-to chunk per field of V; `close_enum_variant(e)` merges them back,
// for the variant recorded in the enum_variant chunk. While split, the discriminant is read from that chunk.

struct P {
    x: usize,
}

enum E {
    A(P),
    B,
}

enum E2 {
    A(u8),
    B(u16),
}

unsafe fn bump(e: &mut E)
//@ req *e |-> E::A(?p0);
//@ ens *e |-> E::A(P { x: 1 });
{
    //@ open_enum_variant(e);
    match *e {
        E::A(ref mut p) => {
            //@ open_points_to(p);
            p.x = 1;
            //@ close_points_to(p);
        }
        E::B => {}
    }
    //@ close_enum_variant(e);
}

// Fractions: a shared borrow of the payload under a fractional chunk.
unsafe fn get(e: &E) -> usize
//@ req [?f](*e) |-> E::A(?p0);
//@ ens [f](*e) |-> E::A(p0) &*& result == p0.x;
{
    //@ open_enum_variant(e);
    let r = match *e {
        E::A(ref p) => {
            //@ open_points_to(p);
            let x = p.x;
            //@ close_points_to(p, f);
            x
        }
        E::B => 0
    };
    //@ close_enum_variant(e);
    r
}

unsafe fn set_either(e: &mut E2)
//@ req *e |-> ?v;
//@ ens *e |-> ?w &*& w == E2::A(1) || w == E2::B(2);
{
    //@ open_enum_variant(e);
    match *e {
        E2::A(ref mut a) => { *a = 1; }
        E2::B(ref mut b) => { *b = 2; }
    }
    //@ close_enum_variant(e);
}

// The variant cannot change through a split and a merge.
unsafe fn variant_changes(e: &mut E2)
//@ req *e |-> E2::B(?x);
//@ ens *e |-> E2::A(?y); //~should_fail
{
    //@ open_enum_variant(e);
    match *e {
        E2::A(ref mut a) => { *a = 1; }
        E2::B(ref mut b) => { *b = 2; }
    }
    //@ close_enum_variant(e);
}

// An enum field of a struct with a lifetime parameter (as StrSearcher's `searcher`).
struct S<'a> {
    r: &'a u8,
    f: E,
}

impl<'a> S<'a> {
    unsafe fn bump(&mut self)
    //@ req (*self).f |-> E::A(?p0);
    //@ ens (*self).f |-> E::A(P { x: 1 });
    {
        //@ open_enum_variant(&(*self).f);
        match self.f {
            E::A(ref mut p) => {
                //@ open_points_to(p);
                p.x = 1;
                //@ close_points_to(p);
            }
            E::B => {}
        }
        //@ close_enum_variant(&(*self).f);
    }
}

unsafe fn take(p: *mut u16)
//@ req *p |-> _;
//@ ens true;
{
    //@ leak *p |-> _;
}

// A merge needs every field chunk of the variant.
unsafe fn merge_without_field(e: &mut E2)
//@ req *e |-> E2::B(?x);
//@ ens *e |-> E2::B(x);
{
    //@ open_enum_variant(e);
    match *e {
        E2::A(_) => {}
        E2::B(ref mut b) => { take(b); }
    }
    //@ close_enum_variant(e); //~should_fail
}

// While the fields are split off, the whole enum value is not available (reading a field by value reads it).
unsafe fn whole_while_split(e: &mut E2) -> u16
//@ req *e |-> E2::B(?x);
//@ ens *e |-> E2::B(x);
{
    //@ open_enum_variant(e);
    let r = match *e { E2::A(a) => a as u16, E2::B(b) => b }; //~should_fail
    //@ close_enum_variant(e);
    r
}

// rustc stores the tag of `N` in the bool's invalid values (a niche), so its payload cannot be borrowed in place.
enum N {
    A(bool),
    B,
}

unsafe fn niche(n: &mut N)
//@ req *n |-> ?v;
//@ ens *n |-> ?w;
{
    match *n {
        N::A(ref mut b) => { *b = true; } //~should_fail
        N::B => {}
    }
}

fn main() {}
