// verifast_options{ignore_unwind_paths}
// ATTACK A2b: a std trait fn called on a type parameter; the impl that runs is not known (it can be this crate's).
// Expected: refused at the directive. "No such function ...clone__alt" means the check did not fire.

struct S { x: u8 }

impl Clone for S {
    fn clone(&self) -> S {
        S { x: 0 }
    }
}

unsafe fn gen<T: Clone>(x: &T) -> T
//@ req [_]frac_borrow(?k, ref_initialized_::<T>(x)) &*& [?q]lifetime_token(k) &*& thread_token(?t);
//@ ens false;
{
    x.clone() //~contract_clone__alt
}

fn caller(s: &S) -> S {
    unsafe { gen(s) }
}

fn main() {}
