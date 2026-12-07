// verifast_options{ignore_unwind_paths}

// The spec of [MaybeUninit<T>]::assume_init_ref.

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::mem::MaybeUninit;
//@ use std::mem::MaybeUninit;

unsafe fn all<T>(s: &[MaybeUninit<T>]) -> *const [T]
//@ req [?f](s as *MaybeUninit<T>)[..s.len()] |-> ?ms &*& 0 < f &*& forall(ms, std::mem::MaybeUninit_is_init) == true;
//@ ens [f](s as *MaybeUninit<T>)[..s.len()] |-> ms &*& result as *T == s as *T &*& result.len() == s.len();
{
    unsafe { s.assume_init_ref() as *const [T] }
}

unsafe fn empty<T>(s: &[MaybeUninit<T>]) -> *const [T]
//@ req [?f](s as *MaybeUninit<T>)[..s.len()] |-> ?ms &*& 0 < f &*& s.len() == 0;
//@ ens [f](s as *MaybeUninit<T>)[..s.len()] |-> ms &*& result.len() == 0;
{
    //@ open [f]array(s as *MaybeUninit<T>, _, _);
    //@ close [f]array(s as *MaybeUninit<T>, 0, ms);
    unsafe { s.assume_init_ref() as *const [T] }
}

unsafe fn not_initialized<T>(s: &[MaybeUninit<T>]) -> *const [T]
//@ req [?f](s as *MaybeUninit<T>)[..s.len()] |-> ?ms &*& 0 < f;
//@ ens [f](s as *MaybeUninit<T>)[..s.len()] |-> ms;
{
    unsafe { s.assume_init_ref() as *const [T] } //~should_fail
}

// The last element is not known to be initialized.
unsafe fn last_not_initialized<T>(s: &[MaybeUninit<T>]) -> *const [T]
//@ req [?f](s as *MaybeUninit<T>)[..s.len()] |-> cons(?m0, cons(?m1, nil)) &*& 0 < f &*& m0.inner() != none;
//@ ens [f](s as *MaybeUninit<T>)[..s.len()] |-> _;
{
    unsafe { s.assume_init_ref() as *const [T] } //~should_fail
}

unsafe fn no_permission<T>(s: &[MaybeUninit<T>]) -> *const [T]
//@ req true;
//@ ens true;
{
    unsafe { s.assume_init_ref() as *const [T] } //~should_fail
}

// The fraction of a chunk is positive (G286), so nobody can call this, and the spec's own `0 < f` holds here. `fraction_zero` tries to.
unsafe fn fraction_not_positive<T>(s: &[MaybeUninit<T>]) -> *const [T]
//@ req exists::<real>(?f) &*& f <= 0 &*& [f]array::<MaybeUninit<T>>(s as *MaybeUninit<T>, s.len(), ?ms) &*& forall(ms, std::mem::MaybeUninit_is_init) == true;
//@ ens [f]array::<MaybeUninit<T>>(s as *MaybeUninit<T>, s.len(), ms);
{
    unsafe { s.assume_init_ref() as *const [T] }
}

unsafe fn fraction_zero<T>(s: &[MaybeUninit<T>]) -> *const [T]
//@ req array::<MaybeUninit<T>>(s as *MaybeUninit<T>, s.len(), ?ms) &*& forall(ms, std::mem::MaybeUninit_is_init) == true;
//@ ens array::<MaybeUninit<T>>(s as *MaybeUninit<T>, s.len(), ms);
{
    //@ close exists::<real>(0);
    unsafe { fraction_not_positive(s) } //~should_fail
}

unsafe fn after_free()
//@ req true;
//@ ens true;
{
    unsafe {
        let layout = Layout::new::<u8>();
        let b = alloc(layout);
        if b.is_null() { handle_alloc_error(layout) }
        *b = 1;
        let p = b as *mut MaybeUninit<u8>;
        //@ std::mem::close_MaybeUninit(p);
        //@ close array::<MaybeUninit<u8>>(p + 1, 0, _);
        //@ close array::<MaybeUninit<u8>>(p, 1, _);
        let m = std::slice::from_raw_parts_mut(p, 1);
        //@ let q = m as *MaybeUninit<u8>;
        //@ open array::<MaybeUninit<u8>>(q, 1, _);
        //@ points_to_limits(q);
        //@ let r = precreate_slice_ref::<MaybeUninit<u8>>(q, 1);
        //@ open slice_ref_init_perm::<MaybeUninit<u8>>(r, q, 1);
        //@ init_ref_readonly::<MaybeUninit<u8>>(r, 1/2);
        //@ points_to_limits(r);
        //@ close slice_ref_initialized::<MaybeUninit<u8>>(r + 1, 0);
        //@ close slice_ref_initialized::<MaybeUninit<u8>>(r, 1);
        let s: &[MaybeUninit<u8>] = &*m;
        //@ close [1/2]array::<MaybeUninit<u8>>(r + 1, 0, _);
        //@ close [1/2]array::<MaybeUninit<u8>>(r, 1, _);
        s.assume_init_ref();
        //@ open [1/2]array::<MaybeUninit<u8>>(r, 1, _);
        //@ open slice_ref_initialized::<MaybeUninit<u8>>(r, 1);
        //@ end_ref_readonly::<MaybeUninit<u8>>(r);
        //@ close array::<MaybeUninit<u8>>(q, 1, _);
        //@ end_slice_mut::<MaybeUninit<u8>>(q, p, 1);
        //@ open array::<MaybeUninit<u8>>(p, 1, _);
        //@ open array::<MaybeUninit<u8>>(p + 1, 0, _);
        //@ std::mem::open_MaybeUninit(p);
        dealloc(b, layout);
        s.assume_init_ref(); //~should_fail
    }
}

// The result gives no access to the elements as T.
unsafe fn no_new_access(s: &[MaybeUninit<u8>]) -> u8
//@ req [?f](s as *MaybeUninit<u8>)[..s.len()] |-> ?ms &*& 0 < f &*& 0 < s.len() &*& forall(ms, std::mem::MaybeUninit_is_init) == true;
//@ ens [f](s as *MaybeUninit<u8>)[..s.len()] |-> ms;
{
    unsafe {
        let r = s.assume_init_ref() as *const [u8] as *const u8;
        *r //~should_fail
    }
}

unsafe fn consistent<T>(s: &[MaybeUninit<T>]) -> *const [T]
//@ req [?f](s as *MaybeUninit<T>)[..s.len()] |-> ?ms &*& 0 < f &*& forall(ms, std::mem::MaybeUninit_is_init) == true;
//@ ens false; //~should_fail
{
    unsafe { s.assume_init_ref() as *const [T] }
}

fn main() {}
