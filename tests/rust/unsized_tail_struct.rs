// A struct whose only field is a slice (as core::ffi::CStr, `struct CStr { inner: [c_char] }`):
// - a pointer to it has the slice's length as metadata; the field pointer keeps it (last_field_ptr);
// - its full borrow content is the elements of the slice (an array chunk), as for a `[T]` place;
// - a shared reference to it can be made from a `&[u8]` (`&*(b as *const [u8] as *const S)`), by setting up the elements
//   (open_ref_init_perm_slice, close_ref_initialized_slice);
// - its share can be defined from the bytes, and `&self` can be reborrowed (reborrow_ref_implicit for an unsized T).

#[repr(transparent)]
pub struct S {
    inner: [u8],
}

/*@

// The bytes of an S at l.
pred_ctor S_bytes(l: *S)(;) =
    slice_ptr_valid::<u8>(&(*l).inner as *u8, ptr_len(l)) == true &*& (&(*l).inner as *u8)[..ptr_len(l)] |-> ?bs;

pred <S>.own(t, v) = true;

pred <S>.share(k, t, l) = [_]frac_borrow(k, S_bytes(l));

// What is needed to end a new shared slice p, made from the bytes at x.
pred readonly_end_tokens(p: *u8, x: *u8, n: i32, f: real) =
    if n <= 0 { pointer_within_limits(x) == true } else { ref_readonly_end_token::<u8>(p, x, f) &*& readonly_end_tokens(p + 1, x + 1, n - 1, f) };

lem init_bytes_readonly(p: *u8, x: *u8, n: i32)
    req slice_ref_init_perm::<u8>(p, x, n) &*& [?f]x[..n] |-> ?bs &*& (p as pointer).address == (x as pointer).address;
    ens readonly_end_tokens(p, x, n, f/2) &*& [f/2]x[..n] |-> bs &*& [f/2]p[..n] |-> bs &*& slice_ref_initialized::<u8>(p, n);
{
    open slice_ref_init_perm::<u8>(p, x, n);
    open array::<u8>(x, n, bs);
    if n <= 0 {
        assert ptr_provenance_min_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_min_addr(ref_origin_provenance((x as pointer).provenance));
        assert ptr_provenance_max_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_max_addr(ref_origin_provenance((x as pointer).provenance));
        close [f/2]array::<u8>(x, n, bs);
        close [f/2]array::<u8>(x, n, bs);
        close [f/2]array::<u8>(p, n, bs);
        close slice_ref_initialized::<u8>(p, n);
        close readonly_end_tokens(p, x, n, f/2);
    } else {
        init_ref_readonly(p, 1/2);
        init_bytes_readonly(p + 1, x + 1, n - 1);
        points_to_limits(p);
        close [f/2]array::<u8>(x, n, bs);
        close [f/2]array::<u8>(p, n, bs);
        close slice_ref_initialized::<u8>(p, n);
        close readonly_end_tokens(p, x, n, f/2);
    }
}

lem end_bytes_readonly(p: *u8, x: *u8, n: i32)
    req readonly_end_tokens(p, x, n, ?f) &*& [f]p[..n] |-> ?bs &*& slice_ref_initialized::<u8>(p, n);
    ens [f]x[..n] |-> bs;
{
    open readonly_end_tokens(p, x, n, f);
    open slice_ref_initialized::<u8>(p, n);
    open array::<u8>(p, n, bs);
    if n <= 0 {
        close [f]array::<u8>(x, n, bs);
    } else {
        end_ref_readonly::<u8>(p);
        end_bytes_readonly(p + 1, x + 1, n - 1);
        points_to_limits(x);
        close [f]array::<u8>(x, n, bs);
    }
}

lem S_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *S)
    req lifetime_inclusion(k1, k) == true &*& [_]S_share(k, t, l);
    ens [_]S_share(k1, t, l);
{
    open S_share(k, t, l);
    frac_borrow_mono(k, k1, S_bytes(l));
    close S_share(k1, t, l);
    leak S_share(k1, t, l);
}

lem S_share_full(k: lifetime_t, t: thread_id_t, l: *S)
    req atomic_mask(MaskTop) &*& full_borrow(k, S_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]S_share(k, t, l) &*& [q]lifetime_token(k);
{
    produce_lem_ptr_chunk implies(S_full_borrow_content(t, l), S_bytes(l))() {
        open S_full_borrow_content(t, l)();
        open S_own(t, _);
        close S_bytes(l)();
    } {
        produce_lem_ptr_chunk implies(S_bytes(l), S_full_borrow_content(t, l))() {
            open S_bytes(l)();
            assert (&(*l).inner as *u8)[..ptr_len(l)] |-> ?bs;
            close S_own(t, S { inner: slice_of_elems(bs) });
            close S_full_borrow_content(t, l)();
        } {
            full_borrow_implies(k, S_full_borrow_content(t, l), S_bytes(l));
        }
    }
    full_borrow_into_frac_m(k, S_bytes(l));
    close S_share(k, t, l);
    leak S_share(k, t, l);
}

lem init_ref_S(p: *S)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]S_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]S_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open S_share(k, t, x);
    ref_init_perm_inv::<S>();
    open_frac_borrow_for_init_ref_lemma(S_bytes(x), q);
    open [?fr]S_bytes(x)();
    let n = ptr_len(x);
    assert [fr](&(*x).inner as *u8)[..n] |-> ?bs;
    open_ref_init_perm_S(p);
    open_ref_init_perm_slice(&(*p).inner);
    init_bytes_readonly(&(*p).inner as *u8, &(*x).inner as *u8, n);
    assert ptr_provenance_min_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_min_addr(ref_origin_provenance((x as pointer).provenance));
    assert ptr_provenance_max_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_max_addr(ref_origin_provenance((x as pointer).provenance));
    close_ref_initialized_slice(&(*p).inner);
    close_ref_initialized_S(p, 1);
    close [fr/2]S_bytes(p)();
    {
        pred Ctx() = readonly_end_tokens(&(*p).inner as *u8, &(*x).inner as *u8, n, fr/2) &*& [fr/2](&(*x).inner as *u8)[..n] |-> bs &*&
            ptr_len(p) == n &*& slice_ptr_valid::<u8>(&(*x).inner as *u8, n) == true;
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<S>(Ctx, fr, S_bytes(p), p, S_bytes(x))() {
            open Ctx();
            open [fr/2]S_bytes(p)();
            open_ref_initialized_S(p);
            open_ref_initialized_slice(&(*p).inner);
            end_bytes_readonly(&(*p).inner as *u8, &(*x).inner as *u8, n);
            close [fr]S_bytes(x)();
        } {
            close Ctx();
            close_frac_borrow_for_init_ref_lemma::<S>();
        }
    }
    close S_share(k, t, p);
    leak S_share(k, t, p);
}

@*/

impl S {
    // Safe: the length is the metadata of self.
    pub fn len<'a>(&'a self) -> usize {
        //@ open S_share('a, _t, self);
        //@ let fp = open_frac_borrow('a, S_bytes(self), _q_a);
        //@ open [fp]S_bytes(self)();
        let n = self.inner.len();
        //@ close [fp]S_bytes(self)();
        //@ close_frac_borrow(fp, S_bytes(self));
        n
    }

    // (A safe method that reborrows `&self` through init_ref_share is not possible: init_ref_share stays Sized-only, see
    // unsized_tail_str_field.rs. A reborrow with the evidence at hand is reborrow_alive below.)
}

// From the bytes of a slice: `&*(b as *const [u8] as *const S)`. The new reference is set up from the bytes.
unsafe fn from_bytes<'a>(b: &'a [u8]) -> &'a S
//@ req [?f](b as *u8)[..b.len()] |-> ?bs &*& slice_ptr_valid::<u8>(b as *u8, b.len()) == true;
//@ ens [f/2](b as *u8)[..b.len()] |-> bs &*& [f/2](&(*result).inner as *u8)[..ptr_len(result)] |-> bs &*& ptr_len(result) == b.len() &*& ref_initialized(result);
{
    //@ let x = b as *S;
    //@ let p = precreate_ref(x);
    //@ open_ref_init_perm_S(p);
    //@ open_ref_init_perm_slice(&(*p).inner);
    //@ init_bytes_readonly(&(*p).inner as *u8, &(*x).inner as *u8, b.len());
    //@ assert ptr_provenance_min_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_min_addr(ref_origin_provenance((x as pointer).provenance));
    //@ assert ptr_provenance_max_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_max_addr(ref_origin_provenance((x as pointer).provenance));
    //@ close_ref_initialized_slice(&(*p).inner);
    //@ close_ref_initialized_S(p, 1);
    //@ leak readonly_end_tokens(_, _, _, _);
    unsafe { &*(b as *const [u8] as *const S) }
}

// The metadata is the slice's length, not another number.
unsafe fn from_bytes_wrong_len<'a>(b: &'a [u8]) -> &'a S
//@ req [?f](b as *u8)[..b.len()] |-> ?bs &*& slice_ptr_valid::<u8>(b as *u8, b.len()) == true;
//@ ens ptr_len(result) == b.len() + 1; //~should_fail
{
    //@ let x = b as *S;
    //@ let p = precreate_ref(x);
    //@ open_ref_init_perm_S(p);
    //@ open_ref_init_perm_slice(&(*p).inner);
    //@ init_bytes_readonly(&(*p).inner as *u8, &(*x).inner as *u8, b.len());
    //@ assert ptr_provenance_min_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_min_addr(ref_origin_provenance((x as pointer).provenance));
    //@ assert ptr_provenance_max_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_max_addr(ref_origin_provenance((x as pointer).provenance));
    //@ close_ref_initialized_slice(&(*p).inner);
    //@ close_ref_initialized_S(p, 1);
    //@ leak readonly_end_tokens(_, _, _, _);
    unsafe { &*(b as *const [u8] as *const S) }
}

// The elements of a slice reference that is set up are not chunks: reading needs the points-to chunk.
unsafe fn read_without_bytes(p: *const S) -> u8
//@ req [_]ref_initialized(p) &*& 1 <= ptr_len(p);
//@ ens true;
{
    //@ open_ref_initialized_S(p);
    //@ open_ref_initialized_slice(&(*p).inner);
    unsafe { *((&raw const (*p).inner) as *const u8) } //~should_fail
}

// A shared reference that is not set up, or whose lifetime may have ended (its memory freed), cannot be reborrowed.
unsafe fn reborrow_dead<'a>(s: &'a S) -> &'a S
//@ req [_]frac_borrow('a, ref_initialized_(s));
//@ ens true;
{
    id(s) //~should_fail
}

unsafe fn reborrow_alive<'a>(s: &'a S) -> bool
//@ req [_]frac_borrow('a, ref_initialized_(s)) &*& [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a) &*& result;
{
    let r = id(s);
    r as *const S == s as *const S
}

unsafe fn id<'a>(s: &'a S) -> &'a S
//@ req true;
//@ ens result == s;
//@ on_unwind_ens false;
{
    s
}

fn main() {}
