// SOUNDNESS (G396). open_struct gives the struct's bytes as an array, which says that the address is within its limits. A struct without fields has no chunks, so without a
// check of the address that would follow from nothing, for any address.

pub struct Empty {}
pub struct Nested { e: Empty }
pub struct Array { a: [u8; 0] }
pub struct Generic<const N: usize> { a: [u32; N] }
pub struct One { a: u8 }

/*@

fix outside() -> pointer { pointer_ctor(null_pointer_provenance, usize::MAX + 5, pointer_metadata_none) }

lem empty(p: *Empty)
    req true;
    ens true;
{
    open_struct(p); //~should_fail
}

lem empty_outside()
    req true;
    ens true;
{
    open_struct(outside as *Empty); //~should_fail
}

lem empty_at_null(p: *Empty)
    req pointer_within_limits(p) == true;
    ens true;
{
    open_struct(p); //~should_fail
}

lem nested(p: *Nested)
    req true;
    ens true;
{
    open_struct(p); //~should_fail
}

// The array chunk is within its limits, but it can be at null.
lem array(p: *Array)
    req (&(*p).a as *u8)[..0] |-?-> _;
    ens true;
{
    open_struct(p); //~should_fail
}

// The array chunk doesn't say that the address is aligned.
lem unaligned(p: *Generic<0>)
    req (&(*p).a as *u32)[..0] |-?-> _ &*& p as usize != 0 &*& pointer_within_limits(p) == true;
    ens true;
{
    open_struct(p); //~should_fail
}

// In the other direction, close_struct needs a valid address too.
lem close_at_null(p: *Empty)
    req (p as *u8)[..std::mem::size_of::<Empty>()] |-?-> _ &*& std::mem::size_of::<Empty>() == 0 &*& p as usize % std::mem::align_of::<Empty>() == 0;
    ens true;
{
    close_struct(p); //~should_fail
}

// Honest uses.

lem ok_empty(p: *Empty)
    req p as usize != 0 &*& pointer_within_limits(p) == true;
    ens (p as *u8)[..std::mem::size_of::<Empty>()] |-?-> _;
{
    open_struct(p);
}

lem ok_points_to(p: *Empty)
    req *p |-> ?v;
    ens (p as *u8)[..std::mem::size_of::<Empty>()] |-?-> _;
{
    open_points_to(p);
    open_struct(p);
}

lem ok_one(p: *One)
    req (*p).a |-> ?v;
    ens (p as *u8)[..std::mem::size_of::<One>()] |-?-> _;
{
    open_struct(p);
}

@*/

fn main() {}
