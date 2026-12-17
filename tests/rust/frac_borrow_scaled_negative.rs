// frac_borrow_implies_scaled needs a positive coefficient (G285).

/*@

fix one() -> real { 1 }
fix minus_one() -> real { one() - 2 }
fix nothing() -> real { one() - 1 }

pred_ctor cell(p: *u32)(;) = *p |-> ?v;
pred_ctor negative_cell(p: *u32)(;) = [minus_one()]cell(p)();

// negative_cell = [-1]cell, so scaledp(-1, negative_cell) could be closed from a full cell. A borrow of negative_cell would give `false`.
// This already fails at the first negative fraction (G286). The next lemma tests the condition of frac_borrow_implies_scaled itself.
lem negative(k: lifetime_t, p: *u32)
    nonghost_callers_only
    req *p |-> ?v0 &*& [?q]lifetime_token(k);
    ens false;
{
    close cell(p)();
    close [minus_one()]negative_cell(p)(); //~should_fail
    close scaledp(minus_one(), negative_cell(p))();
    borrow(k, scaledp(minus_one(), negative_cell(p)));
    full_borrow_into_frac(k, scaledp(minus_one(), negative_cell(p)));
    frac_borrow_implies_scaled(k, minus_one(), negative_cell(p));
    open_frac_borrow_strong_(k, negative_cell(p), q);
    assert [?f]negative_cell(p)() &*& 0 < f;
    open [f]negative_cell(p)();
    open [_]cell(p)();
}

lem negative_coef(k: lifetime_t, p: *u32)
    nonghost_callers_only
    req [_]frac_borrow(k, scaledp(minus_one(), negative_cell(p)));
    ens [_]frac_borrow(k, negative_cell(p));
{
    frac_borrow_implies_scaled(k, minus_one(), negative_cell(p)); //~should_fail
}

lem zero_coef(k: lifetime_t, p: *u32)
    nonghost_callers_only
    req [_]frac_borrow(k, scaledp(nothing(), cell(p)));
    ens [_]frac_borrow(k, cell(p));
{
    frac_borrow_implies_scaled(k, nothing(), cell(p)); //~should_fail
}

lem unknown_coef(k: lifetime_t, p: *u32, c: real)
    nonghost_callers_only
    req [_]frac_borrow(k, scaledp(c, cell(p)));
    ens [_]frac_borrow(k, cell(p));
{
    frac_borrow_implies_scaled(k, c, cell(p)); //~should_fail
}

// Lending a fraction of a place works: its coefficient is positive.
lem positive(k: lifetime_t, p: *u32)
    nonghost_callers_only
    req [?c](*p |-> ?v);
    ens [_]frac_borrow(k, cell(p)) &*& borrow_end_token(k, scaledp(c, cell(p)));
{
    close [c]cell(p)();
    close scaledp(c, cell(p))();
    borrow(k, scaledp(c, cell(p)));
    full_borrow_into_frac(k, scaledp(c, cell(p)));
    frac_borrow_implies_scaled(k, c, cell(p));
}

@*/

fn main() {}
