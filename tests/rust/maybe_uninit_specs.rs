// verifast_options{ignore_unwind_paths}

// The specs of MaybeUninit::new, assume_init and the slice versions of assume_init_ref and assume_init_mut (G122), and the lemma
// that a MaybeUninit<T> owns nothing (G82)

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::mem::MaybeUninit;

unsafe fn round_trip(x: u8) -> u8
//@ req true;
//@ ens result == x;
{
    let m = MaybeUninit::new(x);
    m.assume_init()
}

unsafe fn not_known_to_be_init(m: MaybeUninit<u8>) -> u8
//@ req true;
//@ ens true;
{
    m.assume_init() //~should_fail
}

unsafe fn slice_ref<'a>(s: &'a [MaybeUninit<u8>]) -> &'a [u8]
//@ req [?f](s as *MaybeUninit<u8>)[..s.len()] |-> ?ms &*& 0 < f &*& forall(ms, std::mem::MaybeUninit_is_init) == true;
//@ ens [f](s as *MaybeUninit<u8>)[..s.len()] |-> ms &*& result as *u8 == s as *u8 &*& result.len() == s.len();
{
    s.assume_init_ref()
}

unsafe fn slice_ref_uninit<'a>(s: &'a [MaybeUninit<u8>]) -> &'a [u8]
//@ req [?f](s as *MaybeUninit<u8>)[..s.len()] |-> ?vs &*& 0 < f;
//@ ens [f](s as *MaybeUninit<u8>)[..s.len()] |-> vs;
{
    s.assume_init_ref() //~should_fail
}

unsafe fn slice_mut<'a>(s: &'a mut [MaybeUninit<u8>]) -> &'a mut [u8]
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens (s as *u8)[..s.len()] |-> vs &*& result as *u8 == s as *u8 &*& result.len() == s.len();
{
    s.assume_init_mut()
}

unsafe fn slice_mut_shared<'a>(s: &'a mut [MaybeUninit<u8>]) -> &'a mut [u8]
//@ req [1/2](s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens true;
{
    s.assume_init_mut() //~should_fail
}

unsafe fn slice_mut_uninit<'a>(s: &'a mut [MaybeUninit<u8>]) -> &'a mut [u8]
//@ req (s as *MaybeUninit<u8>)[..s.len()] |-> ?ms &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens true;
{
    s.assume_init_mut() //~should_fail
}

unsafe fn slice_mut_address_not_valid<'a>(s: &'a mut [MaybeUninit<u8>]) -> &'a mut [u8]
//@ req (s as *u8)[..s.len()] |-> ?vs;
//@ ens (s as *u8)[..s.len()] |-> vs;
{
    s.assume_init_mut() //~should_fail
}

unsafe fn slice_mut_after_free()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    let s = std::ptr::slice_from_raw_parts_mut(p as *mut MaybeUninit<u8>, 1);
    dealloc(p, layout);
    (&mut *s).assume_init_mut(); //~should_fail
}

//@ use std::mem::MaybeUninit;

/*@

lem owns_nothing<T>(t: thread_id_t, v: MaybeUninit<T>)
    req true;
    ens <MaybeUninit<T>>.own(t, v);
{
    std::mem::close_MaybeUninit_own(t, v);
}

lem not_the_value<T>(t: thread_id_t, v: T)
    req true;
    ens <T>.own(t, v); //~should_fail
{
    std::mem::close_MaybeUninit_own(t, MaybeUninit::new(v));
}

@*/

fn main() {}
