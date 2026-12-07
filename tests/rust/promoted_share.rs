// SOUNDNESS (G365): `&Never { n: 0 }` is a constant, which VeriFast does not verify, but it takes the reference to be owned, so it takes
// `<Never>.share` to hold. All lemmas are proved, and Never is not Copy. Other crates can call `get().check()`.

pub struct Never { n: u32 }

/*@

pred <Never>.own(t, v) = false;

pred <Never>.share(k, t, l) = false;

lem Never_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Never)
    req lifetime_inclusion(k1, k) == true &*& [_]Never_share(k, t, l);
    ens [_]Never_share(k1, t, l);
{
    open Never_share(k, t, l);
}

lem Never_share_full(k: lifetime_t, t: thread_id_t, l: *Never)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, Never_full_borrow_content(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]Never_share(k, t, l);
{
    open_full_borrow_strong_m_(k, Never_full_borrow_content(t, l));
    open Never_full_borrow_content(t, l)();
    open Never_own(t, _);
}

lem init_ref_Never(p: *Never)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Never_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Never_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open Never_share(k, t, x);
}

@*/

impl Never {
    pub fn check<'a>(&'a self) {
        //@ open Never_share('a, _t, self);
        //@ assert false;
        unsafe { *(8 as *mut u8) = 1; }
    }
}

pub fn get() -> &'static Never {
    let r: &'static Never = &Never { n: 0 }; //~should_fail
    //@ open Shared_ref_own::<'static, Never>()(_t, r);
    r
}

fn main() {}
