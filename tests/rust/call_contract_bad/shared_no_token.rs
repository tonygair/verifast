// verifast_options{ignore_unwind_paths}
// Must fail: assume_init_ref__shared needs the whole thread token (here the caller has none).
use std::mem::MaybeUninit;

unsafe fn shared_ref<'a, T>(m: *const MaybeUninit<T>) -> &'a T
//@ req [_](<T>.share)(?k, ?t, m as *T) &*& [?q]lifetime_token(k) &*& [?g]ref_initialized(m);
//@ ens true;
{
    //@ reborrow_ref_(m);
    unsafe { (&*m).assume_init_ref() } //~contract_assume_init_ref__shared
}

fn main() {}
