// SOUNDNESS. The fraction of a chunk is positive. Merging a leaked fraction with a normal one relies on that, but any fraction of a
// predicate that costs nothing could be closed, put inside another predicate, and leaked. See also ../negative_fraction.c.
use std::cell::UnsafeCell;

struct Empty {}
struct Cell32 { v: UnsafeCell<u32> }

/*@

fix one() -> real { 1 }
fix m1() -> real { one() - 2 }

pred_ctor cell(p: *u32)(;) = *p |-> ?v;
pred T(;) = true;
pred W(c: real, p: *u32;) = [c]T() &*& cell(p)();

// The merge assumed 0 < e * m1(), and opening the cell gives 0 < e.
lem leaked_negative(p: *u32)
    req *p |-> ?v0;
    ens false;
{
    close cell(p)();
    close [m1()]T(); //~should_fail
    close W(m1(), p);
    leak W(m1(), p);
    assert [?e]W(m1(), p);
    close [1/2]T();
    open [e]W(m1(), p);
    assert [?g]T();
    assert g == 1/2 + e * m1();
    open [e]cell(p)();
    assert 0 < e;
    assert 1/2 < g;
}

// The same with a positive fraction.
lem leaked_positive(p: *u32)
    req *p |-> ?v0;
    ens [?g]T() &*& 1/2 < g;
{
    close cell(p)();
    close [one()]T();
    close W(one(), p);
    leak W(one(), p);
    assert [?e]W(one(), p);
    close [1/2]T();
    open [e]W(one(), p);
    assert [?g]T();
    open [e]cell(p)();
}

lem close_any(r: real)
    req true;
    ens [r]T();
{
    close [r]T(); //~should_fail
}

lem close_zero()
    req true;
    ens [0]T();
{
    close [0]T(); //~should_fail
}

// VeriFast closes T by itself.
lem auto_close_any(r: real)
    req true;
    ens [r]T(); //~should_fail
{
}

lem auto_close_positive(r: real)
    req 0 < r;
    ens [r]T();
{
}

lem auto_close_nested(p: *u32)
    req cell(p)();
    ens W(0, p);
{
    close W(0, p); //~should_fail
}

lem auto_close_empty_array(p: *u32)
    req pointer_within_limits(p) == true;
    ens [m1()](p[..0] |-> ?vs); //~should_fail
{
}

lem close_empty_struct(p: *Empty)
    req is_valid_ref_address(p) == true;
    ens false;
{
    close_points_to(p, m1()); //~should_fail
}

lem close_empty_struct_positive(p: *Empty, f: real)
    req is_valid_ref_address(p) == true &*& 0 < f;
    ens [f](*p |-> ?v);
{
    close_points_to(p, f);
}

lem ref_initialized_phantom(p: *std::marker::PhantomData<u8>)
    req is_valid_ref_address(p) == true;
    ens false;
{
    std::marker::close_ref_initialized_PhantomData::<u8>(p, m1()); //~should_fail
}

lem ref_initialized_cell(p: *Cell32)
    req is_valid_ref_address(p) == true;
    ens false;
{
    close_ref_initialized_Cell32(p, m1()); //~should_fail
}

lem ref_initialized_positive(p: *std::marker::PhantomData<u8>, q: *Cell32, f: real)
    req 0 < f &*& is_valid_ref_address(p) == true &*& is_valid_ref_address(q) == true;
    ens [f]ref_initialized::<std::marker::PhantomData<u8>>(p) &*& [f]ref_initialized::<Cell32>(q);
{
    std::marker::close_ref_initialized_PhantomData::<u8>(p, f);
    close_ref_initialized_Cell32(q, f);
}

// Consuming junk() takes the whole heap, not a junk() chunk, so no chunk shows that the fraction is positive.
pred J(c: real) = [c]junk();
pred_ctor JC(c: real)() = [c]junk();

lem junk_contract(f: real)
    req [f]junk();
    ens 0 < f;
{
    leak [f]junk();
}

lem junk_call()
    req true;
    ens false;
{
    junk_contract(m1()); //~should_fail
}

lem junk_pred()
    req true;
    ens false;
{
    close J(m1()); //~should_fail
    open J(m1());
}

lem junk_pred_ctor()
    req true;
    ens false;
{
    close JC(m1())(); //~should_fail
    open JC(m1())();
}

lem junk_zero()
    req true;
    ens [0]junk(); //~should_fail
{
}

lem junk_any(f: real)
    req true;
    ens [f]junk(); //~should_fail
{
}

lem junk_bound()
    req true;
    ens true;
{
    assert [?f]junk(); //~should_fail
}

lem junk_positive(p: *u32, f: real)
    req *p |-> ?v &*& 0 < f;
    ens junk();
{
    close J(f);
    open J(f);
    junk_contract(f);
    close JC(one())();
    open JC(one())();
    close [1/2]J(f);
    open [1/2]J(f);
}

lem junk_dummy()
    req true;
    ens [_]junk();
{
    leak junk();
}

// What a proof gets from this: any chunk shows that its fraction is positive.
lem positive(P: pred(;))
    req [?f]P();
    ens [f]P() &*& 0 < f;
{
}

lem reopen(p: *u32, c: real)
    req [?f]W(c, p);
    ens [f]W(c, p);
{
    open [f]W(c, p);
    open [f*c]T();
    close [f*c]T();
    close [f]W(c, p);
}

@*/

fn main() {}
