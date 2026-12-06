// verifast_options{ignore_unwind_paths}
// Borrowing a field of an enum variant in place, read-only (`match *e { E::A(ref x) => .. }`). Works for every
// non-generic enum, also if rustc stores the tag in a field's invalid values (a niche, as for N).

struct P {
    x: usize,
    b: bool,
}

enum N {
    Nan,
    Zero,
    A(P),
}

unsafe fn get(n: &N) -> usize
//@ req [?f](*n) |-> N::A(?p0);
//@ ens [f](*n) |-> N::A(p0) &*& result == p0.x;
{
    //@ open_enum_variant_shared(n);
    let r = match *n {
        N::A(ref p) => {
            //@ open_points_to(p);
            let x = p.x;
            //@ close_points_to(p, f/2);
            x
        }
        _ => 0
    };
    //@ close_enum_variant_shared(n);
    r
}

// The fields cannot be written while they are split off, even if the whole enum was owned.
unsafe fn set(n: &mut N)
//@ req *n |-> N::A(?p0);
//@ ens *n |-> _;
{
    //@ open_enum_variant_shared(n);
    match *n {
        N::A(ref mut p) => {
            //@ open_points_to(p);
            p.b = true; //~should_fail
            //@ close_points_to(p);
        }
        _ => {}
    }
    //@ close_enum_variant_shared(n);
}

// Nor can the enum be overwritten.
unsafe fn overwrite(n: &mut N)
//@ req *n |-> N::A(?p0);
//@ ens *n |-> _;
{
    //@ open_enum_variant_shared(n);
    *n = N::Nan; //~should_fail
    //@ close_enum_variant_shared(n);
}

// A merge needs the field chunks.
unsafe fn merge_without_field(n: &N)
//@ req [?f](*n) |-> N::A(?p0);
//@ ens [f](*n) |-> N::A(p0);
{
    //@ open_enum_variant_shared(n);
    //@ leak [_]points_to::<P>(_, _);
    //@ close_enum_variant_shared(n); //~should_fail
}

// The full split stays refused for an enum with a niche.
unsafe fn full_split(n: &mut N)
//@ req *n |-> ?v;
//@ ens *n |-> ?w;
{
    //@ open_enum_variant(n); //~should_fail
    //@ close_enum_variant(n);
}

fn main() {}
